#![forbid(unsafe_code)]

pub mod agg;
pub mod batch;
pub mod expr;
pub mod fixtures;
mod live;
pub mod optimize;
mod plan_exec;
pub mod rel;
pub mod stream;
mod window_sum;

pub use live::execute_live_program;
pub use plan_exec::{LiveHost, LiveSinkWriter, SourceCallbacks};
pub use stream::VmError;
