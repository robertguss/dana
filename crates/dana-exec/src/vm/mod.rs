#![forbid(unsafe_code)]

pub mod agg;
pub mod batch;
pub mod budget;
pub mod expr;
pub mod fixtures;
mod join_stream;
mod live;
mod live_build;
pub mod optimize;
mod plan_exec;
pub mod rel;
mod rel_window;
pub mod stream;
pub mod superacc;
mod window_sum;

pub use live::execute_live_program;
pub use plan_exec::{LiveHost, LiveSinkWriter, SourceCallbacks};
pub use stream::{IntoPushFlow, PushFlow, VmError};
