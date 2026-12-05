module

public import Silmaril.Wasm.Wax.Full.Decompile.Stack.Defs
public import Silmaril.Wasm.Validation.Check.ValidateFinal
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Stack

@[expose] public section

/-! # Typed expression recovery: exact and total on valid modules

* Every forest `foldModule?` returns flattens back to the corresponding function body, so
  the recovered trees represent the code exactly (no instruction dropped, added or
  reordered; dead code included).
* On every valid module (`validate?` succeeds) `foldModule?` succeeds.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Stack

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile.Fold

/-- A folded body flattens back to the body. -/
theorem flatten_foldFunc {C : Context} {f : Func} {ts : List Term} (h : foldFunc? C f = some ts) :
    flattenList ts = f.body :=
  Proofs.Wasm.Wax.Full.Decompile.Stack.flatten_foldFunc h

/-- **Exactness.** The folded bodies of a module flatten back to its function bodies. -/
theorem flatten_foldModule {m : Module} {tss : List (List Term)} (h : foldModule? m = some tss) :
    tss.map flattenList = m.funcs.map Func.body :=
  Proofs.Wasm.Wax.Full.Decompile.Stack.flatten_foldModule h

/-- **Totality on valid modules.** -/
theorem foldModule_isSome {m : Module} (h : (validate? m).isSome) : (foldModule? m).isSome :=
  Proofs.Wasm.Wax.Full.Decompile.Stack.foldModule_isSome h

/-- On a valid module, `foldModule?` returns forests that flatten to the function bodies. -/
theorem foldModule_of_valid {m : Module} (h : ModuleValid m) :
    ∃ tss, foldModule? m = some tss ∧ tss.map flattenList = m.funcs.map Func.body := by
  obtain ⟨tss, h⟩ := Option.isSome_iff_exists.mp (foldModule_isSome (validate?_isSome_iff.mpr h))
  exact ⟨tss, h, flatten_foldModule h⟩

end Silmaril.Wasm.Wax.Full.Decompile.Stack
