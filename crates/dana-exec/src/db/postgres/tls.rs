#![forbid(unsafe_code)]

use crate::db::{PostgresUri, SslMode};
use rustls::client::WebPkiServerVerifier;
use rustls::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
use rustls::crypto::CryptoProvider;
use rustls::crypto::{verify_tls12_signature, verify_tls13_signature};
use rustls::{
    CertificateError, ClientConfig, DigitallySignedStruct, Error as TlsError, RootCertStore,
    SignatureScheme,
};
use rustls_pki_types::pem::PemObject;
use rustls_pki_types::{CertificateDer, PrivateKeyDer, ServerName, UnixTime};
use std::sync::Arc;
use tokio_postgres_rustls::MakeRustlsConnect;

#[derive(Debug)]
struct VerifyCaOnlyVerifier {
    inner: Arc<WebPkiServerVerifier>,
}

impl ServerCertVerifier for VerifyCaOnlyVerifier {
    fn verify_server_cert(
        &self,
        end_entity: &CertificateDer<'_>,
        intermediates: &[CertificateDer<'_>],
        server_name: &ServerName<'_>,
        ocsp_response: &[u8],
        now: UnixTime,
    ) -> Result<ServerCertVerified, TlsError> {
        match self.inner.verify_server_cert(
            end_entity,
            intermediates,
            server_name,
            ocsp_response,
            now,
        ) {
            Ok(ok) => Ok(ok),
            Err(TlsError::InvalidCertificate(
                CertificateError::NotValidForName | CertificateError::NotValidForNameContext { .. },
            )) => Ok(ServerCertVerified::assertion()),
            Err(err) => Err(err),
        }
    }

    fn verify_tls12_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, TlsError> {
        self.inner.verify_tls12_signature(message, cert, dss)
    }

    fn verify_tls13_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, TlsError> {
        self.inner.verify_tls13_signature(message, cert, dss)
    }

    fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
        self.inner.supported_verify_schemes()
    }
}

#[derive(Debug)]
struct NoCertVerifyVerifier {
    provider: Arc<CryptoProvider>,
}

impl ServerCertVerifier for NoCertVerifyVerifier {
    fn verify_server_cert(
        &self,
        _end_entity: &CertificateDer<'_>,
        _intermediates: &[CertificateDer<'_>],
        _server_name: &ServerName<'_>,
        _ocsp_response: &[u8],
        _now: UnixTime,
    ) -> Result<ServerCertVerified, TlsError> {
        Ok(ServerCertVerified::assertion())
    }

    fn verify_tls12_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, TlsError> {
        verify_tls12_signature(
            message,
            cert,
            dss,
            &self.provider.signature_verification_algorithms,
        )
    }

    fn verify_tls13_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, TlsError> {
        verify_tls13_signature(
            message,
            cert,
            dss,
            &self.provider.signature_verification_algorithms,
        )
    }

    fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
        self.provider
            .signature_verification_algorithms
            .supported_schemes()
    }
}

fn load_root_store(sslrootcert: Option<&str>) -> Result<RootCertStore, String> {
    let mut store = RootCertStore::empty();
    if let Some(path) = sslrootcert {
        let iter = CertificateDer::pem_file_iter(path)
            .map_err(|e| format!("failed to open PostgreSQL sslrootcert: {e}"))?;
        let mut added = 0usize;
        for item in iter {
            let cert = item.map_err(|e| format!("invalid PEM in PostgreSQL sslrootcert: {e}"))?;
            store
                .add(cert)
                .map_err(|e| format!("failed to load PostgreSQL sslrootcert: {e}"))?;
            added += 1;
        }
        if added == 0 {
            return Err("PostgreSQL sslrootcert contained no PEM certificates".into());
        }
    } else {
        let loaded = rustls_native_certs::load_native_certs();
        let (added, _) = store.add_parsable_certificates(loaded.certs);
        if added == 0 {
            return Err("no system TLS root certificates available for PostgreSQL".into());
        }
    }
    Ok(store)
}

pub fn build_rustls_client_config(uri: &PostgresUri) -> Result<ClientConfig, String> {
    #[expect(
        deprecated,
        reason = "ring is the vetted TLS crypto provider in Phase 2"
    )]
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let base = ClientConfig::builder_with_provider(Arc::clone(&provider))
        .with_safe_default_protocol_versions()
        .map_err(|e| format!("TLS protocol configuration failed: {e}"))?;

    let wants_client_auth = match (&uri.sslcert, &uri.sslkey) {
        (Some(cert_path), Some(key_buf)) => {
            let iter = CertificateDer::pem_file_iter(cert_path)
                .map_err(|e| format!("failed to open PostgreSQL sslcert: {e}"))?;
            let mut certs = Vec::new();
            for item in iter {
                certs.push(item.map_err(|e| format!("invalid PEM in PostgreSQL sslcert: {e}"))?);
            }
            if certs.is_empty() {
                return Err("PostgreSQL sslcert contained no PEM certificates".into());
            }
            let key = PrivateKeyDer::from_pem_slice(key_buf.as_bytes())
                .map_err(|e| format!("invalid PEM in PostgreSQL sslkey: {e}"))?;
            Some((certs, key))
        }
        (None, None) => None,
        _ => {
            return Err("sslcert and sslkey must both be specified for PostgreSQL mTLS".into());
        }
    };

    let config = match uri.sslmode {
        SslMode::VerifyFull => {
            let roots = load_root_store(uri.sslrootcert.as_deref())?;
            let with_roots = base.with_root_certificates(roots);
            match wants_client_auth {
                Some((certs, key)) => {
                    with_roots.with_client_auth_cert(certs, key).map_err(|e| {
                        format!("PostgreSQL mTLS client cert configuration failed: {e}")
                    })?
                }
                None => with_roots.with_no_client_auth(),
            }
        }
        SslMode::VerifyCa => {
            let roots = Arc::new(load_root_store(uri.sslrootcert.as_deref())?);
            let inner = WebPkiServerVerifier::builder_with_provider(roots, Arc::clone(&provider))
                .build()
                .map_err(|e| format!("PostgreSQL TLS verifier setup failed: {e}"))?;
            let verifier = Arc::new(VerifyCaOnlyVerifier { inner });
            let with_verifier = base.dangerous().with_custom_certificate_verifier(verifier);
            match wants_client_auth {
                Some((certs, key)) => {
                    with_verifier
                        .with_client_auth_cert(certs, key)
                        .map_err(|e| {
                            format!("PostgreSQL mTLS client cert configuration failed: {e}")
                        })?
                }
                None => with_verifier.with_no_client_auth(),
            }
        }
        SslMode::Require | SslMode::Prefer => {
            let verifier = Arc::new(NoCertVerifyVerifier {
                provider: Arc::clone(&provider),
            });
            let with_verifier = base.dangerous().with_custom_certificate_verifier(verifier);
            match wants_client_auth {
                Some((certs, key)) => {
                    with_verifier
                        .with_client_auth_cert(certs, key)
                        .map_err(|e| {
                            format!("PostgreSQL mTLS client cert configuration failed: {e}")
                        })?
                }
                None => with_verifier.with_no_client_auth(),
            }
        }
        SslMode::Disable => {
            return Err("TLS client configuration requested for sslmode=disable".into());
        }
    };
    Ok(config)
}

pub fn build_pg_tls_connector(uri: &PostgresUri) -> Result<MakeRustlsConnect, String> {
    let config = build_rustls_client_config(uri)?;
    Ok(MakeRustlsConnect::new(config))
}
