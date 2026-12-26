//! The MIR of a function of a source text, for unit tests.

use std::io::Write as _;
use std::sync::Mutex;

use rustc_driver::{Callbacks, Compilation};
use rustc_interface::interface::Compiler;
use rustc_middle::mir::Body;
use rustc_middle::ty::TyCtxt;

type MirInspector = dyn for<'tcx> FnOnce(TyCtxt<'tcx>, Body<'tcx>) + Send;

struct TestCallbacks {
    function_name: &'static str,
    inspect: Option<Box<MirInspector>>,
}

impl Callbacks for TestCallbacks {
    fn after_analysis<'tcx>(&mut self, _compiler: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let local_def_id = tcx
            .mir_keys(())
            .iter()
            .copied()
            .filter(|local_def_id| tcx.def_kind(*local_def_id).is_fn_like())
            .find(|local_def_id| {
                tcx.item_name(local_def_id.to_def_id()).as_str() == self.function_name
            })
            .unwrap_or_else(|| panic!("function `{}` was not compiled", self.function_name));
        let body = tcx.optimized_mir(local_def_id.to_def_id()).clone();
        let inspect = self
            .inspect
            .take()
            .expect("MIR inspector was already called");
        inspect(tcx, body);
        Compilation::Stop
    }
}

/// Calls `inspect` with the optimized MIR of the function `function_name` of `source`, compiled
/// with `rustc_args`.
pub fn with_optimized_mir(
    rustc_args: &[&str],
    source: &str,
    function_name: &'static str,
    inspect: impl for<'tcx> FnOnce(TyCtxt<'tcx>, Body<'tcx>) + Send + 'static,
) {
    // rustc_driver installs process-global compiler state, so do not run embedded compilers in
    // parallel when the test harness executes these focused tests on different worker threads.
    static RUSTC_DRIVER: Mutex<()> = Mutex::new(());
    let _guard = RUSTC_DRIVER
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());

    let mut input = tempfile::Builder::new().suffix(".rs").tempfile().unwrap();
    input.write_all(source.as_bytes()).unwrap();
    let input_path = input.path().display().to_string();
    let args: Vec<String> = [
        "rustc",
        &input_path,
        "--crate-name=test_mir",
        "--crate-type=lib",
        "--edition=2021",
        "-Cdebug-assertions=off",
    ]
    .iter()
    .chain(rustc_args)
    .map(|arg| (*arg).to_owned())
    .collect();
    let mut callbacks = TestCallbacks {
        function_name,
        inspect: Some(Box::new(inspect)),
    };
    rustc_driver::run_compiler(&args, &mut callbacks);
}
