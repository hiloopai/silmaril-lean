module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatMode.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedText.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixedText.Thms

/-! # Validity of the KTree WAT read-back, under explicit premises

The read-back theorems are equalities of Core modules, and they assume less than validity needs:
* **The parser** (`module_ktreesDoc`, `parseSupported_ktreesDoc`, and their folded and mixed
  versions) needs only call-range evidence: every call is below `fs.length`. It needs no
  distinct export names and no width condition.
* **The string theorems** (`textCore_ktreesWatText`, `textCore_ktreesFoldedWatText`,
  `textCore_ktreesMixedWatText`, the `.wax` and round-trip versions) still take the full
  `callsOk fs`. Their layout and lexing steps use it, and no weaker string theorem is proved.
  None of them needs distinct export names.

This file adds validity separately:
* **Validity** (`ktreesMod_valid`). It concludes `ModuleValid (ktreesMod fs)`, the
  propositional validation relation, from three premises:
  * `fs.length < 2 ^ 32`;
  * **distinct export names**;
  * `callsOk fs`: every call targets an existing function **of the caller's width**.

  It is obtained from the production checker through `validate?_isSome_iff`. The theorems here
  state `ModuleValid`; they do not restate it as `(validate? _).isSome`.
* **Read-back results are valid** (`textCore_valid_*`, `roundTrip_valid_ktrees`). Whatever
  `CoreWat.textCore` returns satisfies `ModuleValid`, on each text it reads:
  * Wax's `.plain` text;
  * the native `.wax` printer's output;
  * the folded text;
  * the mixed flat/folded text, for every plan assignment `P`
    (`textCore_valid_ktreesMixedWatText`).

  The round trip ends in a valid module. The premises are the string theorems' plus distinct
  export names.
* **The premises are needed** (`dup_exports_invalid`, `call_width_invalid`). These are direct
  executable statements, kernel-checked by `decide +kernel`: production `validate?` returns
  `none`
  * with two exports named `"f"`;
  * with an `i32` function calling an `i64` function, although every call target exists.

  That the two counterexamples still read back through `textCore` is only executable evidence
  (`KTreesWatValid.Tests`), not a theorem.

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

/-- `textCore` on the mixed flat/folded text returns a valid module, for every plan
assignment. -/
theorem textCore_valid_ktreesMixedWatText (P : (f : KFn) → KMix f.2) (fs : List (String × KFn))
    (hlen : fs.length < 2 ^ 32) (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    ∃ m, CoreWat.textCore (ktreesMixedWatText P fs) = some m ∧ ModuleValid m :=
  ⟨_, textCore_ktreesMixedWatText P fs hlen hcalls hn, ktreesMod_valid fs hlen hnd hcalls⟩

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
