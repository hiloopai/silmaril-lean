module

public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Proofs.Wasm.Wax.Full.DashD

public section

/-! # Full `-D` compilation goes through a kept configuration's module

`compile` and `compileWat` on source bytes with `-D` bindings (`Options.defines`, decoded
from the command line by `wax-full-lean`) run the front end, then lower. Assume the
bindings assign every scanned variable a value of its kind (`Conditions.Assigns`),
specialization walks every collected condition (`Conditions.occUnwalkedModule` empty), and
the executable exhaustive exploration `Conditions.configurations` succeeds (no budget or
cap exit). Then, for some kept configuration `ρ`, with `mc` the module
`specialize [("<configuration>", .bool true)] (Conditions.apply vs ρ m)` (the module
`Pipeline.checkConfigurations` builds for `ρ`):

* `mc` has no open condition (`Conditions.Thms.specialize_full_resolves`), so `compile` and
  `compileWat` take their no-conditional branch;
* `compileWat o mode src` is the ordinary `toWat o mode` on `mc` (lowering, then
  rendering);
* `compile o src` is the ordinary `toOutput o` on `mc` (lowering, resolving, validating,
  which returns an `Output`), followed by binary encoding (`Binary.outputBytes`);
* those later stages read the options' features only (`toWat_defines`,
  `toOutput_defines`).

The representative comes from the exploration's success; nothing here covers a budget
or cap exit.

What is not claimed:
* that the lowering `checkConfigurations` stores for `ρ` is the one `-D` computes, or
  that a cache hit in it returns the right lowering. Its cache compares modules with the
  derived `BEq` of the nested syntax, which is opaque, so even "the check succeeded, so
  the `-D` lowering succeeds" is not derivable (#8290). `DashD.Tests` checks the
  agreement on fixtures only;
* anything for partial assignments, an empty `-D`, or modules outside
  `occUnwalkedModule m = []`;
* anything about the module with open conditionals (`lowerConditional`, the stitched
  output), or upstream's runs. -/

namespace Silmaril.Wasm.Wax.Full.DashD

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Pipeline Silmaril.Wasm.Wax.Full.Target

/-- The stages after the front end read the options' features only. -/
theorem toWat_defines (o : Options) (d : List (String × CondValue)) (mode : Wat.Mode)
    (m : Module Loc) : toWat { o with defines := d } mode m = toWat o mode m := rfl

theorem toOutput_defines (o : Options) (d : List (String × CondValue)) (m : Module Loc) :
    toOutput { o with defines := d } m = toOutput o m := rfl

/-- **WAT under full `-D`**: `compileWat` is the ordinary `toWat` (lowering, then
rendering) on a kept configuration's specialized module. -/
theorem compileWat_full {o : Options} {src : ByteArray} {m : Module Loc} {vs : Conditions.Vars}
    {cap budget : Nat} {cs : List Conditions.Config} (mode : Wat.Mode)
    (hparse : parseBytes src = .ok m)
    (hscan : (openConds m).foldlM Conditions.scan [] = .ok vs)
    (hA : Conditions.Assigns vs o.defines) (henv : o.defines ≠ [])
    (hu : Conditions.occUnwalkedModule m = [])
    (hconf : Conditions.configurations vs (openConds m) cap budget = .ok cs) :
    ∃ ρ ∈ cs, compileWat o mode src =
      ((specialize [("<configuration>", .bool true)] (Conditions.apply vs ρ m)).mapError
        Error.specialize >>= toWat o mode) :=
  Proofs.Wasm.Wax.Full.DashD.compileWat_full mode hparse hscan hA henv hu hconf

/-- **Binary under full `-D`**: `compile` is the ordinary `toOutput` (which returns an
`Output`) followed by binary encoding, on a kept configuration's specialized module. -/
theorem compile_full {o : Options} {src : ByteArray} {m : Module Loc} {vs : Conditions.Vars}
    {cap budget : Nat} {cs : List Conditions.Config} (hparse : parseBytes src = .ok m)
    (hscan : (openConds m).foldlM Conditions.scan [] = .ok vs)
    (hA : Conditions.Assigns vs o.defines) (henv : o.defines ≠ [])
    (hu : Conditions.occUnwalkedModule m = [])
    (hconf : Conditions.configurations vs (openConds m) cap budget = .ok cs) :
    ∃ ρ ∈ cs, compile o src =
      ((specialize [("<configuration>", .bool true)] (Conditions.apply vs ρ m)).mapError
        Error.specialize >>= fun mc =>
          toOutput o mc >>= fun out => (Binary.outputBytes out).mapError Error.encode) :=
  Proofs.Wasm.Wax.Full.DashD.compile_full hparse hscan hA henv hu hconf

end Silmaril.Wasm.Wax.Full.DashD
