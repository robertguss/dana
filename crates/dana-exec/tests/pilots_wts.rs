#![forbid(unsafe_code)]

mod common;
#[path = "common/repo.rs"]
mod repo;
mod pilots_wts {
    pub mod enrollment;
    pub mod helpers;
    pub mod registrar;
    pub mod release;
    pub mod vm_live;
}
