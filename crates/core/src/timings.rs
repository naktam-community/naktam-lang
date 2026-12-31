//! Opt-in, per-invocation wall clocks. No timestamps, names or shared buffers
//! are allocated on the ordinary path. Measurements are never checker inputs.
use std::{
    cell::RefCell,
    sync::{Arc, Mutex},
    time::{Duration, Instant},
};

pub const ELABORATE: &str = "elaborate";
pub const REPLAY: &str = "replay";
pub const REINSTATED: &str = "replay-reuse";
pub const EXPORT: &str = "export";
pub const SIGNATURE: &str = "signature";
pub const DEFINITION: &str = "definition";
pub const DATA: &str = "data";

pub struct Sample {
    pub phase: &'static str,
    pub header: Option<(&'static str, String)>,
    pub elapsed: Duration,
}

type Buffer = Arc<Mutex<Vec<Sample>>>;
thread_local! {
    static ACTIVE: RefCell<Option<Buffer>> = const { RefCell::new(None) };
}

struct Restore(Option<Buffer>);
impl Drop for Restore {
    fn drop(&mut self) {
        ACTIVE.set(self.0.take());
    }
}

fn scoped<T>(buffer: Option<Buffer>, f: impl FnOnce() -> T) -> T {
    let _restore = Restore(ACTIVE.replace(buffer));
    f()
}

pub fn capture<T>(f: impl FnOnce() -> T) -> (T, Vec<Sample>) {
    let buffer = Buffer::default();
    let result = scoped(Some(buffer.clone()), f);
    let samples = std::mem::take(&mut *buffer.lock().unwrap());
    (result, samples)
}

/// Don't attribute bootstrap declarations to the user's program.
pub fn suspend<T>(f: impl FnOnce() -> T) -> T {
    scoped(None, f)
}

pub(crate) fn inherit<T>(f: impl FnOnce() -> T) -> impl FnOnce() -> T {
    let buffer = ACTIVE.with_borrow(Clone::clone);
    move || scoped(buffer, f)
}

#[must_use]
pub struct Clock<'a> {
    start: Instant,
    phase: &'static str,
    header: Option<(&'static str, &'a str)>,
    buffer: Buffer,
}

impl Clock<'_> {
    pub fn reinstated(&mut self) {
        self.phase = REINSTATED;
    }
}

pub fn phase(phase: &'static str) -> Option<Clock<'static>> {
    ACTIVE.with_borrow(|active| {
        let buffer = active.as_ref()?.clone();
        Some(Clock {
            start: Instant::now(),
            phase,
            header: None,
            buffer,
        })
    })
}

pub fn header<'a>(
    phase_name: &'static str,
    kind: &'static str,
    name: &'a str,
) -> Option<Clock<'a>> {
    let mut clock: Clock<'a> = phase(phase_name)?;
    clock.header = Some((kind, name));
    Some(clock)
}

impl Drop for Clock<'_> {
    fn drop(&mut self) {
        let elapsed = self.start.elapsed();
        let header = self.header.map(|(kind, name)| (kind, name.to_owned()));
        self.buffer.lock().unwrap().push(Sample {
            phase: self.phase,
            header,
            elapsed,
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn worker_clocks_are_scoped_and_bootstrap_can_be_excluded() {
        let (_, samples) = capture(|| {
            suspend(|| assert!(phase(REPLAY).is_none()));
            let work = inherit(|| {
                let _clock = header(ELABORATE, DATA, "Nat");
            });
            std::thread::spawn(work).join().unwrap();
            let _clock = phase(REPLAY);
        });
        assert_eq!(samples.len(), 2);
        assert_eq!(samples[0].header, Some((DATA, "Nat".into())));
        assert_eq!(samples[1].phase, REPLAY);
        assert!(phase(REPLAY).is_none());
    }
}
