//! Isolated POSIX terminal FFI shim.

#![expect(unsafe_code, reason = "isolated POSIX termios/ioctl bindings")]

use std::io::{self, IsTerminal, Read};

pub fn is_stdin_tty() -> bool {
    std::io::stdin().is_terminal()
}

pub fn is_stdout_tty() -> bool {
    std::io::stdout().is_terminal()
}

#[cfg(target_os = "linux")]
const TIOCGWINSZ: usize = 0x5413;
#[cfg(target_os = "macos")]
const TIOCGWINSZ: usize = 0x4008_7468;

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[repr(C)]
#[derive(Default)]
struct Winsize {
    ws_row: u16,
    ws_col: u16,
    ws_xpixel: u16,
    ws_ypixel: u16,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
unsafe extern "C" {
    fn ioctl(fd: i32, request: usize, arg: *mut Winsize) -> i32;
    fn tcgetattr(fd: i32, termios: *mut Termios) -> i32;
    fn tcsetattr(fd: i32, action: i32, termios: *const Termios) -> i32;
}

pub fn terminal_size() -> Option<(u16, u16)> {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        if !is_stdout_tty() {
            return None;
        }
        let mut ws = Winsize::default();
        // SAFETY: `ws` is a valid writable winsize for the ioctl call.
        let rc = unsafe { ioctl(1, TIOCGWINSZ, &mut ws) };
        if rc == 0 && ws.ws_col != 0 && ws.ws_row != 0 {
            Some((ws.ws_col, ws.ws_row))
        } else {
            None
        }
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    None
}

#[cfg(target_os = "linux")]
#[repr(C)]
#[derive(Clone, Copy, Default, Debug)]
struct Termios {
    c_iflag: u32,
    c_oflag: u32,
    c_cflag: u32,
    c_lflag: u32,
    c_line: u8,
    c_cc: [u8; 32],
    c_ispeed: u32,
    c_ospeed: u32,
}

#[cfg(target_os = "macos")]
#[repr(C)]
#[derive(Clone, Copy, Default, Debug)]
struct Termios {
    c_iflag: usize,
    c_oflag: usize,
    c_cflag: usize,
    c_lflag: usize,
    c_cc: [u8; 20],
    c_ispeed: usize,
    c_ospeed: usize,
}

#[cfg(target_os = "linux")]
const ICANON: u32 = 0x0002;
#[cfg(target_os = "linux")]
const ECHO: u32 = 0x0008;
#[cfg(target_os = "linux")]
const ISIG: u32 = 0x0001;
#[cfg(target_os = "linux")]
const IEXTEN: u32 = 0x8000;
#[cfg(target_os = "linux")]
const IXON: u32 = 0x0400;
#[cfg(target_os = "linux")]
const ICRNL: u32 = 0x0100;
#[cfg(target_os = "linux")]
const VMIN: usize = 6;
#[cfg(target_os = "linux")]
const VTIME: usize = 5;

#[cfg(target_os = "macos")]
const ICANON: usize = 0x0000_0100;
#[cfg(target_os = "macos")]
const ECHO: usize = 0x0000_0008;
#[cfg(target_os = "macos")]
const ISIG: usize = 0x0000_0080;
#[cfg(target_os = "macos")]
const IEXTEN: usize = 0x0000_0400;
#[cfg(target_os = "macos")]
const IXON: usize = 0x0000_0200;
#[cfg(target_os = "macos")]
const ICRNL: usize = 0x0000_0100;
#[cfg(target_os = "macos")]
const VMIN: usize = 16;
#[cfg(target_os = "macos")]
const VTIME: usize = 17;

const TCSANOW: i32 = 0;

#[derive(Debug)]
pub struct RawModeGuard {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    orig: Termios,
}

impl RawModeGuard {
    pub fn enter_raw_mode() -> io::Result<Option<Self>> {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            if !is_stdin_tty() {
                return Ok(None);
            }
            let mut orig = Termios::default();
            // SAFETY: `orig` is valid writable memory for tcgetattr.
            if unsafe { tcgetattr(0, &mut orig) } != 0 {
                return Err(io::Error::last_os_error());
            }
            let mut raw = orig;
            raw.c_lflag &= !(ICANON | ECHO | ISIG | IEXTEN);
            raw.c_iflag &= !(IXON | ICRNL);
            raw.c_cc[VMIN] = 1;
            raw.c_cc[VTIME] = 0;
            // SAFETY: `raw` is valid readable memory for tcsetattr.
            if unsafe { tcsetattr(0, TCSANOW, &raw) } != 0 {
                return Err(io::Error::last_os_error());
            }
            Ok(Some(Self { orig }))
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        Ok(None)
    }
}

impl Drop for RawModeGuard {
    fn drop(&mut self) {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        unsafe {
            // SAFETY: `self.orig` is valid readable memory for tcsetattr.
            let _ = tcsetattr(0, TCSANOW, &self.orig);
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KeyEvent {
    Char(char),
    Enter,
    Backspace,
    Delete,
    Tab,
    BackTab,
    Left,
    Right,
    Up,
    Down,
    Home,
    End,
    PageUp,
    PageDown,
    CtrlC,
    CtrlD,
    CtrlA,
    CtrlE,
    CtrlK,
    CtrlU,
    CtrlW,
    CtrlL,
    Esc,
    Eof,
}

fn read_byte<R: Read>(r: &mut R) -> io::Result<Option<u8>> {
    let mut b = [0];
    match r.read(&mut b) {
        Ok(0) => Ok(None),
        Ok(_) => Ok(Some(b[0])),
        Err(e) => Err(e),
    }
}

fn utf8_char<R: Read>(r: &mut R, first: u8) -> io::Result<char> {
    let len = if first < 0x80 {
        1
    } else if first < 0xe0 {
        2
    } else if first < 0xf0 {
        3
    } else {
        4
    };
    let mut bytes = vec![first];
    for _ in 1..len {
        bytes.push(
            read_byte(r)?
                .ok_or_else(|| io::Error::new(io::ErrorKind::UnexpectedEof, "truncated UTF-8"))?,
        );
    }
    String::from_utf8(bytes)
        .ok()
        .and_then(|s| s.chars().next())
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "invalid UTF-8"))
}

pub fn read_key_event<R: Read>(reader: &mut R) -> io::Result<KeyEvent> {
    let Some(b) = read_byte(reader)? else {
        return Ok(KeyEvent::Eof);
    };
    Ok(match b {
        b'\r' | b'\n' => KeyEvent::Enter,
        0x7f | 0x08 => KeyEvent::Backspace,
        b'\t' => KeyEvent::Tab,
        0x01 => KeyEvent::CtrlA,
        0x03 => KeyEvent::CtrlC,
        0x04 => KeyEvent::CtrlD,
        0x05 => KeyEvent::CtrlE,
        0x0b => KeyEvent::CtrlK,
        0x0c => KeyEvent::CtrlL,
        0x15 => KeyEvent::CtrlU,
        0x17 => KeyEvent::CtrlW,
        0x1b => match read_byte(reader)? {
            None => KeyEvent::Esc,
            Some(b'[') => match read_byte(reader)? {
                Some(b'A') => KeyEvent::Up,
                Some(b'B') => KeyEvent::Down,
                Some(b'C') => KeyEvent::Right,
                Some(b'D') => KeyEvent::Left,
                Some(b'H') => KeyEvent::Home,
                Some(b'F') => KeyEvent::End,
                Some(b'Z') => KeyEvent::BackTab,
                Some(d @ b'1'..=b'8') => {
                    if read_byte(reader)? == Some(b'~') {
                        match d {
                            b'1' | b'7' => KeyEvent::Home,
                            b'3' => KeyEvent::Delete,
                            b'4' | b'8' => KeyEvent::End,
                            b'5' => KeyEvent::PageUp,
                            b'6' => KeyEvent::PageDown,
                            _ => KeyEvent::Esc,
                        }
                    } else {
                        KeyEvent::Esc
                    }
                }
                _ => KeyEvent::Esc,
            },
            Some(b'O') => match read_byte(reader)? {
                Some(b'H') => KeyEvent::Home,
                Some(b'F') => KeyEvent::End,
                _ => KeyEvent::Esc,
            },
            _ => KeyEvent::Esc,
        },
        0 => KeyEvent::Eof,
        c => KeyEvent::Char(utf8_char(reader, c)?),
    })
}
