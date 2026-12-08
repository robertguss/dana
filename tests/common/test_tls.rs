#![forbid(unsafe_code)]

use std::io;
use std::net::{Shutdown, TcpStream};
use std::os::{fd::OwnedFd, unix::net::UnixStream};
use std::path::PathBuf;
use std::process::{Command, Stdio};

pub struct TestTlsServer {
    cert: PathBuf,
    key: PathBuf,
}

impl TestTlsServer {
    pub fn new(cert: PathBuf, key: PathBuf) -> Self {
        Self { cert, key }
    }

    pub fn serve(&self, tcp: TcpStream, serve: impl FnOnce(&mut UnixStream)) -> io::Result<()> {
        let (mut local, bridge) = UnixStream::pair()?;
        local.set_read_timeout(tcp.read_timeout()?)?;
        local.set_write_timeout(tcp.write_timeout()?)?;
        let mut child = Command::new("python3")
            .args(["-B", "-c", include_str!("test_tls.py")])
            .arg(&self.cert)
            .arg(&self.key)
            .stdin(Stdio::from(OwnedFd::from(tcp)))
            .stdout(Stdio::from(OwnedFd::from(bridge)))
            .stderr(Stdio::null())
            .spawn()?;
        serve(&mut local);
        let closed = local.shutdown(Shutdown::Both);
        let waited = child.wait();
        closed?;
        waited?;
        Ok(())
    }
}
