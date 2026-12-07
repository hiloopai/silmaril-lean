module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatMode.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedText.Thms

/-! # Validity of the KTree WAT read-back, under explicit premises

The read-back theorems are equalities of Core modules. They need no distinct export names and
only the call-target half of `callsOk`. Validity needs more, and this file states it separately:
* **Validity** (`ktreesMod_valid`). Production validation accepts
  `ktreesMod fs` given three premises:
  * `fs.length < 2 ^ 32`;
  * **distinct export names**;
  * `callsOk fs`: every call targets an existing function **of the caller's width**.
* **Read-back results are valid** (`textCore_valid_*`). Whatever `CoreWat.textCore` returns is
  `ModuleValid`, on each text it reads:
  * Wax's `.plain` text;
  * the native `.wax` printer's output;
  * the folded text.

  Under the same premises, plus the export names' UTF-8 bound, the decompile → render →
  `compileWat` → `textCore` round trip ends in a valid module (`roundTrip_valid_ktrees`).
* **The premises are needed** (`dup_exports_invalid`, `call_width_invalid`). Both facts are
  kernel-checked; the tests show that each counterexample still reads back through `textCore`:
  * with two exports named `"f"`, production `validate?` rejects `ktreesMod`;
  * with a call to a function of the other width, it rejects `ktreesMod` too, although every
    call target exists.

No production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Validation

/-- `textCore` on Wax's `.plain` text returns a valid module. -/
theorem textCore_valid_ktreesWatText (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    ∃ m, CoreWat.textCore (ktreesWatText fs) = some m ∧ ModuleValid m :=
  ⟨_, textCore_ktreesWatText fs hlen hcalls hn, ktreesMod_valid fs hlen hnd hcalls⟩

/-- `textCore` on the native `.wax` printer's output returns a valid module. -/
theorem textCore_valid_renderModule_wax (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) {txt : String}
    (h : Wat.renderModule .wax (ktreesLowered fs) = .ok txt) :
    ∃ m, CoreWat.textCore txt = some m ∧ ModuleValid m :=
  ⟨_, textCore_renderModule_wax_ktreesLowered fs hlen hcalls hn h,
    ktreesMod_valid fs hlen hnd hcalls⟩

/-- `textCore` on the folded text returns a valid module. -/
theorem textCore_valid_ktreesFoldedWatText (fs : List (String × KFn))
    (hlen : fs.length < 2 ^ 32) (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    ∃ m, CoreWat.textCore (ktreesFoldedWatText fs) = some m ∧ ModuleValid m :=
  ⟨_, textCore_ktreesFoldedWatText fs hlen hcalls hn, ktreesMod_valid fs hlen hnd hcalls⟩

/-- The `.plain` round trip ends in a valid module, equal to the original. -/
theorem roundTrip_valid_ktrees (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    ((Convert.decompile (ktreesMod fs)).toOption.bind fun a =>
      (Render.render a).toOption.bind fun s =>
        (Pipeline.compileWat {} .plain s.toUTF8).toOption.bind CoreWat.textCore) =
      some (ktreesMod fs) ∧ ModuleValid (ktreesMod fs) :=
  ⟨roundTrip_ktrees fs hlen hnd hcalls hd hn, ktreesMod_valid fs hlen hnd hcalls⟩

/-- **Distinct export names are needed**: two exports named `"f"` fail production validation. -/
theorem dup_exports_invalid :
    validate? (ktreesMod [("f", ⟨.i32, .param 0⟩), ("f", ⟨.i32, .param 1⟩)]) = none := by
  decide +kernel

/-- **The width half of `callsOk` is needed**: an `i32` function calling an `i64` one fails
production validation, although the call target exists. -/
theorem call_width_invalid :
    validate? (ktreesMod [("f", ⟨.i32, .call 1 (.param 0) (.param 1)⟩),
      ("g", ⟨.i64, .param 1⟩)]) = none := by
  decide +kernel

end Silmaril.Wasm.Wax.Full.Decompile.Param
