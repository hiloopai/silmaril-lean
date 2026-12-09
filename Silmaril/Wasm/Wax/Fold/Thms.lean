module

public import Silmaril.Wasm.Wax.Fold.Defs
import Silmaril.Proofs.Wasm.Wax.Fold

/-! # Folded forests versus flat sequences: injectivity and image

For every arity:

* **Injectivity.** Flattening is injective on well-formed forests: the flat instruction
  sequence determines the folded structure. `decode` is its left inverse.
* **Image.** A sequence is the flattening of a well-formed forest exactly when it passes the
  stack-height check `Stackable`; on such sequences `decode` succeeds and is a right
  inverse of flattening.

Instantiated with `wasmArity`, these say that the expression structure Wax (and folded
WAT) writes is recoverable from the Core instruction stream it lowers to, and characterize
the streams that arise from expression trees.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Fold

variable {α : Type} {A : Arity α}

/-- `decode` inverts flattening on well-formed forests. -/
theorem decode_flattenForest {ts : List (Tree α)} (h : ForestWF A ts) :
    decode A (flattenForest ts) = some ts :=
  Proofs.decode_flattenForest h

/-- Flattening is injective on well-formed forests. -/
theorem flattenForest_injective {ts us : List (Tree α)} (hts : ForestWF A ts)
    (hus : ForestWF A us) (h : flattenForest ts = flattenForest us) : ts = us :=
  Proofs.flattenForest_injective hts hus h

/-- The image of flattening is exactly the stack-height-checked sequences. -/
theorem image_iff (xs : List α) :
    (∃ ts, ForestWF A ts ∧ flattenForest ts = xs) ↔ Stackable A xs :=
  Proofs.image_iff xs

/-- Whatever `decode` returns is a well-formed forest flattening to its input. -/
theorem flatten_decode {xs : List α} {ts : List (Tree α)} (h : decode A xs = some ts) :
    ForestWF A ts ∧ flattenForest ts = xs :=
  Proofs.flatten_decode h

/-- `decode` succeeds exactly on the stack-height-checked sequences. -/
theorem decode_isSome_iff (xs : List α) : (decode A xs).isSome ↔ Stackable A xs := by
  simpa [decode, Stackable, topValues] using Proofs.decodeAux_isSome (A := A) xs []

end Silmaril.Wasm.Wax.Fold

namespace Silmaril.Wasm.Wax.Fold

/-- A module passing `moduleStackable` has every function body equal to the flattening of
a well-formed forest of Core instructions (so its folded form is unique). -/
theorem moduleStackable_sound {w : Silmaril.Wasm.Module} (h : moduleStackable w = true)
    {f : Silmaril.Wasm.Func} (hf : f ∈ w.funcs) :
    ∃ (ctx : SigCtx) (ts : List (Tree Silmaril.Wasm.Instr)),
      ForestWF (wasmArity ctx) ts ∧ flattenForest ts = f.body :=
  Proofs.moduleStackable_sound h hf

end Silmaril.Wasm.Wax.Fold
