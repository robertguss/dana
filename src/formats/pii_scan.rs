//! Content-aware sensitivity classification for schema inference.

/// Sensitivity classes detected by schema inference.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SensitivityTag {
    Pii,
    Financial,
    Health,
    Ferpa,
    Secret,
}

impl SensitivityTag {
    #[must_use]
    pub const fn as_dana_tag(self) -> &'static str {
        match self {
            Self::Pii => "pii",
            Self::Financial => "financial",
            Self::Health => "health",
            Self::Ferpa => "ferpa",
            Self::Secret => "secret",
        }
    }
}

/// Aggregated detector evidence for a column. Raw cell values are never retained.
#[derive(Clone, Debug, PartialEq)]
pub struct PiiFinding {
    pub tag: SensitivityTag,
    pub detector: &'static str,
    pub confidence: f64,
    pub matched_count: usize,
    pub sampled_count: usize,
}

/// Sensitivity findings for one column.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct ColumnScanResult {
    pub findings: Vec<PiiFinding>,
}

impl ColumnScanResult {
    #[must_use]
    pub fn tags(&self, min_confidence: f64) -> Vec<SensitivityTag> {
        let mut tags: Vec<SensitivityTag> = self
            .findings
            .iter()
            .filter(|f| f.confidence >= min_confidence)
            .map(|f| f.tag)
            .collect();
        tags.sort();
        tags.dedup();
        tags
    }

    #[must_use]
    pub fn tag_names(&self, min_confidence: f64) -> Vec<&'static str> {
        let mut tags: Vec<&'static str> = self
            .findings
            .iter()
            .filter(|f| f.confidence >= min_confidence)
            .map(|f| f.tag.as_dana_tag())
            .collect();
        tags.sort_unstable();
        tags.dedup();
        tags
    }

    #[must_use]
    pub fn has_any(&self, min_confidence: f64) -> bool {
        self.findings.iter().any(|f| f.confidence >= min_confidence)
    }
}

pub const DEFAULT_PII_CONFIDENCE: f64 = 0.70;

fn header_hit(
    out: &mut Vec<PiiFinding>,
    tag: SensitivityTag,
    exact: &[&str],
    substrings: &[&str],
    tokens: &[&str],
    normalized: &str,
) {
    if exact.iter().any(|t| tokens.contains(t)) || substrings.iter().any(|p| normalized.contains(p))
    {
        out.push(PiiFinding {
            tag,
            detector: "header",
            confidence: 0.90,
            matched_count: 1,
            sampled_count: 1,
        });
    }
}

/// Scan a column name for conservative sensitivity hints.
#[must_use]
pub fn scan_column_name(name: &str) -> Vec<PiiFinding> {
    let normalized = name.to_ascii_lowercase();
    let tokens: Vec<&str> = normalized.split('_').collect();
    let mut out = Vec::new();
    header_hit(
        &mut out,
        SensitivityTag::Pii,
        &[
            "name",
            "sid",
            "ssn",
            "dob",
            "phone",
            "mobile",
            "email",
            "address",
            "street",
            "passport",
            "ip",
            "ip_address",
            "userid",
            "patientid",
            "studentid",
        ],
        &[
            "email",
            "e_mail",
            "ssn",
            "social_security",
            "phone",
            "mobile",
            "student_id",
            "student_person_id",
            "patient_id",
            "donor_id",
            "user_id",
            "first_name",
            "last_name",
            "full_name",
            "given_name",
            "surname",
            "birth",
            "address",
            "street",
            "passport",
            "driver_license",
            "ip_address",
            "national_id",
        ],
        &tokens,
        &normalized,
    );
    header_hit(
        &mut out,
        SensitivityTag::Financial,
        &["iban", "cvv", "ccn", "pan"],
        &[
            "credit_card",
            "card_number",
            "cc_num",
            "routing_number",
            "bank_account",
            "account_number",
            "swift_bic",
        ],
        &tokens,
        &normalized,
    );
    header_hit(
        &mut out,
        SensitivityTag::Health,
        &["mrn", "npi", "phi", "icd10"],
        &[
            "medical_record",
            "icd_10",
            "diagnosis",
            "prescription",
            "patient_name",
            "health_plan",
        ],
        &tokens,
        &normalized,
    );
    header_hit(
        &mut out,
        SensitivityTag::Ferpa,
        &["gpa", "iep", "ferpa"],
        &[
            "transcript",
            "course_grade",
            "disciplinary",
            "financial_aid",
            "pell_grant",
            "student_record",
        ],
        &tokens,
        &normalized,
    );
    header_hit(
        &mut out,
        SensitivityTag::Secret,
        &["jwt", "secret", "password", "passwd", "bearer"],
        &[
            "api_key",
            "private_key",
            "access_token",
            "refresh_token",
            "auth_token",
            "client_secret",
            "webhook_secret",
        ],
        &tokens,
        &normalized,
    );
    out
}

fn is_email(value: &str) -> bool {
    if value.len() > 254 || value.bytes().any(|b| b.is_ascii_whitespace()) {
        return false;
    }
    let Some((local, domain)) = value.split_once('@') else {
        return false;
    };
    if local.is_empty()
        || local.len() > 64
        || local.starts_with('.')
        || local.ends_with('.')
        || local.contains("..")
        || !local.bytes().all(|b| {
            b.is_ascii_alphanumeric()
                || matches!(
                    b,
                    b'.' | b'!'
                        | b'#'
                        | b'$'
                        | b'%'
                        | b'&'
                        | b'\''
                        | b'*'
                        | b'+'
                        | b'/'
                        | b'='
                        | b'?'
                        | b'^'
                        | b'_'
                        | b'`'
                        | b'{'
                        | b'|'
                        | b'}'
                        | b'~'
                        | b'-'
                )
        })
    {
        return false;
    }
    let labels = domain.split('.');
    let mut label_count = 0usize;
    let mut tld = "";
    for label in labels {
        label_count += 1;
        tld = label;
        if label.is_empty()
            || !label
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'-')
            || label.starts_with('-')
            || label.ends_with('-')
        {
            return false;
        }
    }
    label_count >= 2
        && (2..=24).contains(&tld.len())
        && tld.bytes().all(|b| b.is_ascii_alphabetic())
}

fn is_ssn(value: &str) -> bool {
    let b = value.as_bytes();
    if b.len() != 11 || b[3] != b'-' || b[6] != b'-' {
        return false;
    }
    if !b.iter().enumerate().all(|(i, c)| {
        if i == 3 || i == 6 {
            *c == b'-'
        } else {
            c.is_ascii_digit()
        }
    }) {
        return false;
    }
    let area = (b[0] - b'0') as u16 * 100 + (b[1] - b'0') as u16 * 10 + (b[2] - b'0') as u16;
    let group = (b[4] - b'0') * 10 + (b[5] - b'0');
    let serial = &value[7..11];
    area != 0 && area != 666 && area < 900 && group != 0 && serial != "0000"
}

fn is_phone(value: &str) -> bool {
    let b = value.as_bytes();
    if b.len() >= 11
        && b.len() <= 16
        && b[0] == b'+'
        && b[1].is_ascii_digit()
        && b[1] != b'0'
        && b[1..].iter().all(|c| c.is_ascii_digit())
    {
        return true;
    }
    let digits: Vec<u8> = b.iter().copied().filter(u8::is_ascii_digit).collect();
    if digits.len() != 10 {
        return false;
    }
    if b.len() == 14 {
        return b[0] == b'('
            && b[4] == b')'
            && b[5] == b' '
            && b[9] == b'-'
            && b[1..4].iter().all(|c| c.is_ascii_digit())
            && b[6..9].iter().all(|c| c.is_ascii_digit())
            && b[10..14].iter().all(|c| c.is_ascii_digit());
    }
    b.len() == 12
        && ((b[3] == b'-' && b[7] == b'-') || (b[3] == b'.' && b[7] == b'.'))
        && b.iter().enumerate().all(|(i, c)| {
            if i == 3 || i == 7 {
                true
            } else {
                c.is_ascii_digit()
            }
        })
}

fn luhn_digits_ok(digits: &[u8]) -> bool {
    if digits.is_empty() {
        return false;
    }
    let mut sum = 0u32;
    for (i, d) in digits.iter().rev().enumerate() {
        let mut n = u32::from(d - b'0');
        if i % 2 == 1 {
            n *= 2;
            if n > 9 {
                n -= 9;
            }
        }
        sum += n;
    }
    sum.is_multiple_of(10)
}

fn credit_card_digits(value: &str) -> Option<Vec<u8>> {
    if value.is_empty()
        || !value
            .bytes()
            .all(|b| b.is_ascii_digit() || b == b'-' || b == b' ')
    {
        return None;
    }
    let digits: Vec<u8> = value.bytes().filter(|b| b.is_ascii_digit()).collect();
    (13..=19).contains(&digits.len()).then_some(digits)
}

fn is_credit_card(value: &str) -> bool {
    let Some(digits) = credit_card_digits(value) else {
        return false;
    };
    let prefix2 = u32::from(digits[0] - b'0') * 10 + u32::from(digits[1] - b'0');
    let prefix4 = if digits.len() >= 4 {
        (0..4).fold(0u32, |acc, i| acc * 10 + u32::from(digits[i] - b'0'))
    } else {
        0
    };
    let known = digits[0] == b'4'
        || (51..=55).contains(&prefix2)
        || (2221..=2720).contains(&prefix4)
        || prefix2 == 34
        || prefix2 == 37
        || prefix4 == 6011
        || digits[0] == b'6' && digits[1] == b'5';
    known && luhn_digits_ok(&digits)
}

fn is_iban(value: &str) -> bool {
    let compact: Vec<u8> = value.bytes().filter(|b| *b != b' ').collect();
    if !(15..=34).contains(&compact.len())
        || !compact[0].is_ascii_uppercase()
        || !compact[1].is_ascii_uppercase()
        || !compact[2].is_ascii_digit()
        || !compact[3].is_ascii_digit()
        || !compact[4..].iter().all(|b| b.is_ascii_alphanumeric())
    {
        return false;
    }
    let mut rem = 0u32;
    for b in compact[4..].iter().chain(&compact[..4]) {
        if b.is_ascii_digit() {
            rem = (rem * 10 + u32::from(b - b'0')) % 97;
        } else if b.is_ascii_uppercase() {
            let n = u32::from(b - b'A') + 10;
            rem = (rem * 100 + n) % 97;
        } else {
            return false;
        }
    }
    rem == 1
}

fn is_jwt(value: &str) -> bool {
    if value.len() < 20 {
        return false;
    }
    let parts: Vec<&str> = value.split('.').collect();
    if parts.len() != 3 || parts.iter().any(|p| p.is_empty()) {
        return false;
    }
    parts[0].starts_with("eyJ")
        && parts[1].starts_with("eyJ")
        && parts.iter().all(|p| {
            p.bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
        })
}

fn is_pem_private_key(value: &str) -> bool {
    value.contains("-----BEGIN ") && value.contains("PRIVATE KEY-----")
}

fn is_api_token(value: &str) -> bool {
    if value.len() < 16 || value.bytes().any(|b| b.is_ascii_whitespace()) {
        return false;
    }
    if let Some(rest) = value.strip_prefix("AKIA") {
        return value.len() == 20
            && rest
                .bytes()
                .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit());
    }
    if value.starts_with("AIza") {
        return value.len() >= 35;
    }
    [
        "sk_live_",
        "sk_test_",
        "sk-proj-",
        "ghp_",
        "gho_",
        "github_pat_",
        "xoxb-",
        "xoxp-",
        "glpat-",
    ]
    .iter()
    .any(|p| value.starts_with(p))
}

fn is_icd10(value: &str) -> bool {
    let b = value.as_bytes();
    if b.len() < 3 || b.len() > 8 {
        return false;
    }
    let first = b[0];
    if !first.is_ascii_uppercase()
        || first == b'U'
        || !b[1].is_ascii_digit()
        || !b[2].is_ascii_digit()
    {
        return false;
    }
    if b.len() == 3 {
        return true;
    }
    b[3] == b'.' && b.len() >= 5 && b[4..].iter().all(|c| c.is_ascii_alphanumeric())
}

fn is_npi(value: &str) -> bool {
    if value.len() != 10 || !value.bytes().all(|b| b.is_ascii_digit()) {
        return false;
    }
    let mut digits = Vec::with_capacity(15);
    digits.extend_from_slice(b"80840");
    digits.extend_from_slice(value.as_bytes());
    luhn_digits_ok(&digits)
}

#[derive(Clone, Copy)]
enum Detector {
    Email,
    Ssn,
    Phone,
    CreditCard,
    Iban,
    Jwt,
    Pem,
    ApiToken,
    Icd10,
    Npi,
}

impl Detector {
    const ALL: [Self; 10] = [
        Self::Email,
        Self::Ssn,
        Self::Phone,
        Self::CreditCard,
        Self::Iban,
        Self::Jwt,
        Self::Pem,
        Self::ApiToken,
        Self::Icd10,
        Self::Npi,
    ];

    const fn index(self) -> usize {
        self as usize
    }

    const fn name(self) -> &'static str {
        match self {
            Self::Email => "email",
            Self::Ssn => "us-ssn",
            Self::Phone => "phone",
            Self::CreditCard => "credit-card-luhn",
            Self::Iban => "iban-mod97",
            Self::Jwt => "jwt",
            Self::Pem => "pem-private-key",
            Self::ApiToken => "api-token",
            Self::Icd10 => "icd10",
            Self::Npi => "npi-luhn",
        }
    }

    const fn tag(self) -> SensitivityTag {
        match self {
            Self::Email | Self::Ssn | Self::Phone => SensitivityTag::Pii,
            Self::CreditCard | Self::Iban => SensitivityTag::Financial,
            Self::Jwt | Self::Pem | Self::ApiToken => SensitivityTag::Secret,
            Self::Icd10 | Self::Npi => SensitivityTag::Health,
        }
    }

    fn matches(self, value: &str) -> bool {
        match self {
            Self::Email => is_email(value),
            Self::Ssn => is_ssn(value),
            Self::Phone => is_phone(value),
            Self::CreditCard => is_credit_card(value),
            Self::Iban => is_iban(value),
            Self::Jwt => is_jwt(value),
            Self::Pem => is_pem_private_key(value),
            Self::ApiToken => is_api_token(value),
            Self::Icd10 => is_icd10(value),
            Self::Npi => is_npi(value),
        }
    }
}

/// Streaming column value scanner retaining only aggregate counts.
#[derive(Debug)]
pub struct ColumnPiiScanner {
    header_findings: Vec<PiiFinding>,
    npi_header_hint: bool,
    max_samples: usize,
    sampled: usize,
    counts: [usize; 10],
}

impl ColumnPiiScanner {
    #[must_use]
    pub fn new(col_name: &str, max_samples: usize) -> Self {
        let lower = col_name.to_ascii_lowercase();
        Self {
            header_findings: scan_column_name(col_name),
            npi_header_hint: lower.contains("provider") || lower.contains("npi"),
            max_samples,
            sampled: 0,
            counts: [0; 10],
        }
    }

    pub fn observe(&mut self, value: &str) {
        if self.sampled >= self.max_samples {
            return;
        }
        let trimmed = value.trim();
        self.sampled += 1;
        if trimmed.is_empty() {
            return;
        }
        for detector in Detector::ALL {
            if detector.matches(trimmed) {
                self.counts[detector.index()] += 1;
            }
        }
    }

    #[must_use]
    pub fn finish(&self) -> ColumnScanResult {
        let mut findings = self.header_findings.clone();
        let header_tags: Vec<SensitivityTag> = self.header_findings.iter().map(|f| f.tag).collect();
        for detector in Detector::ALL {
            let matched = self.counts[detector.index()];
            if matched == 0 || self.sampled == 0 {
                continue;
            }
            let ratio = matched as f64 / self.sampled as f64;
            let header_match = header_tags.contains(&detector.tag());
            let confidence = match detector {
                Detector::Jwt | Detector::Pem | Detector::ApiToken => 0.98,
                Detector::Email | Detector::Ssn | Detector::CreditCard | Detector::Iban => {
                    if ratio < 0.25 {
                        continue;
                    }
                    if header_match { 0.98 } else { 0.92 }
                }
                Detector::Phone => {
                    if ratio < 0.40 || (matched < 2 && self.sampled > 2) {
                        continue;
                    }
                    0.85
                }
                Detector::Icd10 => {
                    if !(matched >= 3 && ratio >= 0.50 || header_match && ratio >= 0.30) {
                        continue;
                    }
                    0.85
                }
                Detector::Npi => {
                    let npi_header = header_match || self.npi_header_hint;
                    if !(matched >= 5 && ratio >= 0.80 || npi_header && ratio >= 0.50) {
                        continue;
                    }
                    0.85
                }
            };
            findings.push(PiiFinding {
                tag: detector.tag(),
                detector: detector.name(),
                confidence,
                matched_count: matched,
                sampled_count: self.sampled,
            });
        }
        findings.sort_by(|a, b| a.tag.cmp(&b.tag).then_with(|| a.detector.cmp(b.detector)));
        ColumnScanResult { findings }
    }
}

/// Scan a finite sequence of column values.
#[must_use]
pub fn scan_column_values<'a>(
    col_name: &str,
    values: impl IntoIterator<Item = &'a str>,
    max_samples: usize,
) -> ColumnScanResult {
    let mut scanner = ColumnPiiScanner::new(col_name, max_samples);
    for value in values {
        scanner.observe(value);
    }
    scanner.finish()
}
