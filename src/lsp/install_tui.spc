// Interactive checklist TUI for `super-c lsp` editor selection.
// Supports arrow keys (`Up`/`Down` or `j`/`k`), `Space` to toggle, `a` to select all,
// `Esc` to clear all selections, `Enter` to confirm, and `q`/`Ctrl-C` to cancel.
import stdio;
import unistd;

@platform(macos | ios | linux | android)
extern "C" "unistd.h" {
    fn isatty(fd: i32) i32;
}

@platform(macos | ios)
extern "C" "termios.h" {
    struct termios {
        pub c_iflag: u64,
        pub c_oflag: u64,
        pub c_cflag: u64,
        pub c_lflag: u64,
        pub c_cc: [u8; 20],
        pub c_ispeed: u64,
        pub c_ospeed: u64,
    }
    fn tcgetattr(fd: i32, termios_p: *mut termios) i32;
    fn tcsetattr(fd: i32, optional_actions: i32, termios_p: *const termios) i32;
}

@platform(linux | android)
extern "C" "termios.h" {
    struct termios {
        pub c_iflag: u32,
        pub c_oflag: u32,
        pub c_cflag: u32,
        pub c_lflag: u32,
        pub c_line: u8,
        pub c_cc: [u8; 32],
        pub c_ispeed: u32,
        pub c_ospeed: u32,
    }
    fn tcgetattr(fd: i32, termios_p: *mut termios) i32;
    fn tcsetattr(fd: i32, optional_actions: i32, termios_p: *const termios) i32;
}

@platform(macos | ios)
extern "C" "poll.h" {
    struct pollfd {
        pub fd: i32,
        pub events: i16,
        pub revents: i16,
    }
    fn poll(fds: *mut pollfd, nfds: u32, timeout: i32) i32;
}

@platform(linux | android)
extern "C" "poll.h" {
    struct pollfd {
        pub fd: i32,
        pub events: i16,
        pub revents: i16,
    }
    fn poll(fds: *mut pollfd, nfds: u64, timeout: i32) i32;
}

@platform(windows)
extern "C" "windows.h" {
    @layout(20, 4)
    @import("INPUT_RECORD")
    type INPUT_RECORD;
    fn GetStdHandle(which: u32) *mut void;
    fn GetConsoleMode(handle: *mut void, mode: *mut u32) i32;
    fn SetConsoleMode(handle: *mut void, mode: u32) i32;
    fn ReadConsoleInputW(handle: *mut void, buf: *mut INPUT_RECORD, len: u32, read: *mut u32) i32;
}

/// Return true when standard input is connected to an interactive terminal.
@platform(macos | ios | linux | android)
pub(package) fn stdin_is_tty() bool {
    return unsafe isatty(0) != 0;
}

/// Return true when standard output is connected to an interactive terminal.
@platform(macos | ios | linux | android)
pub(package) fn stdout_is_tty() bool {
    return unsafe isatty(1) != 0;
}

@platform(windows)
pub(package) fn stdin_is_tty() bool {
    // STD_INPUT_HANDLE ((DWORD)-10).
    let h = unsafe GetStdHandle(4294967286u32);
    let mut mode: u32 = 0;
    return unsafe GetConsoleMode(h, &mut mode) != 0;
}

@platform(windows)
pub(package) fn stdout_is_tty() bool {
    // STD_OUTPUT_HANDLE ((DWORD)-11).
    let h = unsafe GetStdHandle(4294967285u32);
    let mut mode: u32 = 0;
    return unsafe GetConsoleMode(h, &mut mode) != 0;
}

@platform(wasm)
pub(package) fn stdin_is_tty() bool {
    return false;
}

@platform(wasm)
pub(package) fn stdout_is_tty() bool {
    return false;
}

/// Return true when both stdin and stdout are interactive terminals.
pub(package) fn is_interactive_tty() bool {
    return stdin_is_tty() && stdout_is_tty();
}

/// Normalized key events consumed by [`PickerState::handle_key`].
@derive(Copy, Eq)
pub(package) enum Key {
    Up,
    Down,
    Space,
    SelectAll,
    Escape,
    Enter,
    Quit,
    Other,
}

/// State transition returned by [`PickerState::handle_key`].
@derive(Copy, Eq)
pub(package) enum PickerAction {
    Continue,
    Confirm,
    Cancel,
}

/// Single row rendered in the editor selection checklist.
pub(package) struct PickerItem {
    pub(package) label: String,
    pub(package) detail: String,
    pub(package) installed: bool,
    pub(package) selected: bool,
}

/// Pure, testable state machine for the interactive editor checklist.
pub(package) struct PickerState {
    pub(package) items: Vector<PickerItem>,
    pub(package) cursor: usize,
}

extend PickerState {
    pub(package) const fn new(items: Vector<PickerItem>) PickerState {
        return PickerState { items: items, cursor: 0 };
    }

    /// Return the count of currently checked items.
    pub(package) const fn selected_count(self: &Self) usize {
        let mut n: usize = 0;
        for i in 0..self.items.len() {
            if self.items[i].selected {
                n += 1;
            }
        }
        return n;
    }

    /// Advance the checklist state by one key event.
    pub(package) const fn handle_key(self: &mut Self, key: Key) PickerAction {
        let len = self.items.len();
        switch key {
            Up => {
                if len > 0 {
                    if self.cursor == 0 {
                        self.cursor = len - 1;
                    } else {
                        self.cursor -= 1;
                    }
                }
                return Continue;
            },
            Down => {
                if len > 0 {
                    self.cursor = (self.cursor + 1) % len;
                }
                return Continue;
            },
            Space => {
                if self.cursor < len {
                    self.items[self.cursor].selected = !self.items[self.cursor].selected;
                }
                return Continue;
            },
            SelectAll => {
                for i in 0..len {
                    self.items[i].selected = true;
                }
                return Continue;
            },
            Escape => {
                for i in 0..len {
                    self.items[i].selected = false;
                }
                return Continue;
            },
            Enter => {
                return Confirm;
            },
            Quit => {
                return Cancel;
            },
            Other => {
                return Continue;
            },
        }
    }

    /// Render the checklist into `out` and return the number of terminal lines written.
    pub(package) fn render(self: &Self, title: str, out: &mut String) usize {
        out.clear();
        let mut lines: usize = 0;
        out.push_str("\x1b[1m");
        out.push_str(title);
        out.push_str("\x1b[0m\n");
        lines += 1;

        let mut max_label: usize = 0;
        for i in 0..self.items.len() {
            if self.items[i].label.len() > max_label {
                max_label = self.items[i].label.len();
            }
        }

        for i in 0..self.items.len() {
            let it = &self.items[i];
            let active = i == self.cursor;
            if active {
                out.push_str("\x1b[36m> ");
            } else {
                out.push_str("  ");
            }
            if it.selected {
                out.push_str("[x] ");
            } else {
                out.push_str("[ ] ");
            }
            out.push_str(&it.label);
            if active {
                out.push_str("\x1b[0m");
            }
            let pad = max_label - it.label.len() + 2;
            for _ in 0..pad {
                out.push_byte(b' ');
            }
            out.push_str("\x1b[2m");
            out.push_str(&it.detail);
            if it.installed {
                out.push_str(" (installed)");
            }
            out.push_str("\x1b[0m\n");
            lines += 1;
        }

        let sel = self.selected_count();
        let sel_s = format("{}", sel);
        out.push_str("\x1b[2m  up/down move | space select | a all | esc clear | enter confirm | q quit  (");
        out.push_str(&sel_s);
        out.push_str(" selected)\x1b[0m\n");
        lines += 1;
        return lines;
    }
}

@platform(macos | ios)
struct RawTerm {
    saved: termios,
    active: bool,
}

@platform(macos | ios)
extend RawTerm {
    fn enter() Option<RawTerm> {
        let mut saved = termios {
            c_iflag: 0,
            c_oflag: 0,
            c_cflag: 0,
            c_lflag: 0,
            c_cc: [0; 20],
            c_ispeed: 0,
            c_ospeed: 0,
        };
        if unsafe tcgetattr(0, &mut saved) != 0 {
            return None;
        }
        let mut raw = saved;
        // Clear ICANON (0x100), ECHO (0x08), and ISIG (0x80) so Ctrl-C arrives as 0x03.
        raw.c_lflag = raw.c_lflag & ~(0x0100u64 | 0x0008u64 | 0x0080u64);
        raw.c_cc[16] = 1; // VMIN
        raw.c_cc[17] = 0; // VTIME
        if unsafe tcsetattr(0, 0, &raw) != 0 {
            return None;
        }
        return Some(RawTerm { saved: saved, active: true });
    }
}

@platform(macos | ios)
extend RawTerm as Free {
    /// Restore saved terminal attributes on drop.
    pub fn free(self: &mut RawTerm) {
        if self.active {
            let _ = unsafe tcsetattr(0, 0, &self.saved);
            self.active = false;
        }
    }
}

@platform(linux | android)
struct RawTerm {
    saved: termios,
    active: bool,
}

@platform(linux | android)
extend RawTerm {
    fn enter() Option<RawTerm> {
        let mut saved = termios {
            c_iflag: 0,
            c_oflag: 0,
            c_cflag: 0,
            c_lflag: 0,
            c_line: 0,
            c_cc: [0; 32],
            c_ispeed: 0,
            c_ospeed: 0,
        };
        if unsafe tcgetattr(0, &mut saved) != 0 {
            return None;
        }
        let mut raw = saved;
        // Clear ICANON (2), ECHO (8), ISIG (1).
        raw.c_lflag = raw.c_lflag & ~(2u32 | 8u32 | 1u32);
        raw.c_cc[6] = 1; // VMIN
        raw.c_cc[5] = 0; // VTIME
        if unsafe tcsetattr(0, 0, &raw) != 0 {
            return None;
        }
        return Some(RawTerm { saved: saved, active: true });
    }
}

@platform(linux | android)
extend RawTerm as Free {
    /// Restore saved terminal attributes on drop.
    pub fn free(self: &mut RawTerm) {
        if self.active {
            let _ = unsafe tcsetattr(0, 0, &self.saved);
            self.active = false;
        }
    }
}

@platform(windows)
struct RawTerm {
    in_handle: *mut void,
    out_handle: *mut void,
    saved_in: u32,
    saved_out: u32,
    active: bool,
}

@platform(windows)
extend RawTerm {
    fn enter() Option<RawTerm> {
        let h_in = unsafe GetStdHandle(4294967286u32);
        let h_out = unsafe GetStdHandle(4294967285u32);
        let mut in_mode: u32 = 0;
        let mut out_mode: u32 = 0;
        if unsafe GetConsoleMode(h_in, &mut in_mode) == 0 {
            return None;
        }
        if unsafe GetConsoleMode(h_out, &mut out_mode) == 0 {
            return None;
        }
        // Clear ENABLE_PROCESSED_INPUT (1), ENABLE_LINE_INPUT (2), ENABLE_ECHO_INPUT (4).
        let raw_in = in_mode & ~(1u32 | 2u32 | 4u32);
        if unsafe SetConsoleMode(h_in, raw_in) == 0 {
            return None;
        }
        // Enable ENABLE_VIRTUAL_TERMINAL_PROCESSING (4) for ANSI escapes when supported.
        let _ = unsafe SetConsoleMode(h_out, out_mode | 4u32);
        return Some(
            RawTerm { in_handle: h_in, out_handle: h_out, saved_in: in_mode, saved_out: out_mode, active: true },
        );
    }
}

@platform(windows)
extend RawTerm as Free {
    /// Restore saved terminal attributes on drop.
    pub fn free(self: &mut RawTerm) {
        if self.active {
            let _ = unsafe SetConsoleMode(self.in_handle, self.saved_in);
            let _ = unsafe SetConsoleMode(self.out_handle, self.saved_out);
            self.active = false;
        }
    }
}

@platform(macos | ios | linux | android)
fn read_byte_blocking() Option<u8> {
    let mut b: u8 = 0;
    let n = unsafe unistd::read(0, &mut b, 1);
    if n <= 0 {
        return None;
    }
    return Some(b);
}

@platform(macos | ios | linux | android)
fn read_byte_timeout_ms(timeout_ms: i32) Option<u8> {
    let mut pfd = pollfd { fd: 0, events: 1, revents: 0 };
    let r = unsafe poll(&mut pfd, 1, timeout_ms);
    if r <= 0 || (pfd.revents & 1) == 0 {
        return None;
    }
    return read_byte_blocking();
}

@platform(macos | ios | linux | android)
fn read_key() Key {
    let b = switch read_byte_blocking() {
        Some(v) => v,
        None => {
            return Quit;
        },
    };
    if b == 3 || b == b'q' || b == b'Q' {
        return Quit;
    }
    if b == b'\r' || b == b'\n' {
        return Enter;
    }
    if b == b' ' {
        return Space;
    }
    if b == b'a' || b == b'A' {
        return SelectAll;
    }
    if b == b'k' {
        return Up;
    }
    if b == b'j' {
        return Down;
    }
    if b == 27 {
        // Distinguish standalone Esc from CSI/SS3 arrow sequences using a short poll timeout.
        let next = switch read_byte_timeout_ms(25) {
            Some(v) => v,
            None => {
                return Escape;
            },
        };
        if next == b'[' || next == b'O' {
            // Drain any optional CSI parameter bytes (0x30..=0x3F) up to a bounded cap.
            for _ in 0..8 {
                let code = switch read_byte_timeout_ms(25) {
                    Some(v) => v,
                    None => {
                        return Other;
                    },
                };
                if code >= 0x30 && code <= 0x3f {
                    continue;
                }
                if code == b'A' {
                    return Up;
                }
                if code == b'B' {
                    return Down;
                }
                return Other;
            }
        }
        return Other;
    }
    return Other;
}

@platform(windows)
fn read_key() Key {
    // INPUT_RECORD is 20 bytes: u16 EventType at 0, KEY_EVENT_RECORD starts at 4:
    // bKeyDown (i32 at 4), wRepeatCount (u16 at 8), wVirtualKeyCode (u16 at 10),
    // wVirtualScanCode (u16 at 12), UnicodeChar (u16 at 14), dwControlKeyState (u32 at 16).
    let h_in = unsafe GetStdHandle(4294967286u32);
    for _ in 0..1024 {
        let mut rec: [u16; 10] = [0; 10];
        let mut got: u32 = 0;
        if unsafe ReadConsoleInputW(h_in, ((&mut rec[0]) as *mut u16) as *mut INPUT_RECORD, 1, &mut got) == 0 || got == 0 {
            return Quit;
        }
        // KEY_EVENT == 1, bKeyDown != 0.
        if rec[0] != 1 || rec[2] == 0 && rec[3] == 0 {
            continue;
        }
        let vk = rec[5];
        let ch = rec[7];
        if ch == 3 || ch == 113 || ch == 81 {
            return Quit;
        }
        if vk == 0x26 {
            return Up;
        }
        if vk == 0x28 {
            return Down;
        }
        if vk == 0x1b {
            return Escape;
        }
        if vk == 0x0d || ch == 10 {
            return Enter;
        }
        if vk == 0x20 || ch == 32 {
            return Space;
        }
        if ch == 97 || ch == 65 {
            return SelectAll;
        }
        if ch == 107 {
            return Up;
        }
        if ch == 106 {
            return Down;
        }
        return Other;
    }
    return Other;
}

@platform(!wasm)
fn write_stdout(s: str) {
    if s.len() == 0 {
        return;
    }
    let out = stdio::stdout();
    let _ = unsafe stdio::fwrite(s.ptr(), 1, s.len(), out);
    let _ = unsafe stdio::fflush(out);
}

/// Run the interactive checklist loop on the active TTY.
/// Returns `true` when the user confirmed with `Enter`, `false` when cancelled or non-TTY.
@platform(!wasm)
pub(package) fn run_picker(title: str, state: &mut PickerState) bool {
    if !is_interactive_tty() || state.items.len() == 0 {
        return false;
    }
    let raw = switch RawTerm::enter() {
        Some(r) => r,
        None => {
            return false;
        },
    };
    let mut frame = String::with_capacity(512);
    write_stdout("\x1b[?25l");
    let mut prev_lines = state.render(title, &mut frame);
    write_stdout(&frame);

    let mut confirmed = false;
    // Bounded event loop (65536 keypresses max per interactive session).
    for _ in 0..65536 {
        let k = read_key();
        let act = state.handle_key(k);
        if act == Confirm {
            confirmed = true;
            break;
        }
        if act == Cancel {
            confirmed = false;
            break;
        }
        let mut redraw = String::with_capacity(512);
        if prev_lines > 0 {
            let up = format("\x1b[{}A\r\x1b[J", prev_lines);
            redraw.push_str(&up);
        }
        prev_lines = state.render(title, &mut frame);
        redraw.push_str(&frame);
        write_stdout(&redraw);
    }

    write_stdout("\x1b[?25h");
    let _ = raw;
    return confirmed;
}

@platform(wasm)
pub(package) fn run_picker(_title: str, _state: &mut PickerState) bool {
    return false;
}
