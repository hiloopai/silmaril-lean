module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.Thms

@[expose] public section

/-! # Proofs: `Source.module?` and `parseSupported?` on Wax's rendering of operator trees

* `bind_of_val`: eliminate an `Option.bind` over a certified result from its value equation
  alone. The scrutinee is unified from the goal. `module?`'s hint and context terms also occur
  inside its proof terms, which `simp`, `rw` and `generalize` cannot rewrite consistently, so
  they are never rewritten in the goal. Each context equation is a separate side goal, closed by
  `provisional_eq` and `refined_eq`.
* `module_wax`: the passes are `fields_passCtx`. The final checks are `refined_eq`, `passCtx_ok`,
  `ordered_passOuts` and `startCount_passOuts`. The built module is `treeMod t (e.code t)` by
  `rfl`.
* `parseCanonical_none`: `parseModule?` needs exactly one top-level `(module …)`, and
  `waxTree t e` is two bare fields.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxModule

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding Silmaril.Wasm.Text.Core

theorem of_val {α : Type} {p : α → Prop} {X : Option (Subtype p)} {v : α}
    (hX : X.map Subtype.val = some v) : p v := by
  obtain ⟨⟨_, h⟩, _, rfl⟩ := Option.map_eq_some_iff.mp hX
  exact h

theorem bind_of_val {α β : Type} {p : α → Prop} {X : Option (Subtype p)} {v : α}
    (hX : X.map Subtype.val = some v) (k : Subtype p → Option β) :
    X.bind k = k ⟨v, of_val hX⟩ := by
  obtain ⟨⟨_, h⟩, rfl, rfl⟩ := Option.map_eq_some_iff.mp hX
  rfl

/-- Both passes, in any context equal to `passCtx t`. -/
theorem fields_of_eq (I : IdCtx) (fs : List SExp) (t : IntType) (e : OpTree)
    (hI : I = passCtx t) (hfs : fs = waxFields t e) :
    (Source.mapCertified (Source.field? I) fs).map Subtype.val = some (passOuts t e) := by
  subst hI hfs
  exact fields_passCtx t e

theorem module_wax (t : IntType) (e : OpTree) :
    (Source.module? (waxTree t e)).map Subtype.val = some (treeMod t (e.code t)) := by
  obtain ⟨⟨_, hf⟩, hm, hv⟩ := Option.map_eq_some_iff.mp (moduleFields_waxTree t e)
  cases hv
  simp only [Source.module?, hm, Option.bind_eq_bind, Option.bind_some]
  rw [bind_of_val (fields_of_eq _ _ t e ?h1 ?f1)]
  case h1 => exact provisional_eq t e
  case f1 => rfl
  rw [bind_of_val (fields_of_eq _ _ t e ?h2 ?f2)]
  case h2 => exact refined_eq t e
  case f2 => rfl
  split
  · split
    · split
      · split
        · rfl
        · exact absurd (startCount_passOuts t e) ‹_›
      · exact absurd (ordered_passOuts t e) ‹_›
    · exact absurd (refined_eq t e ▸ passCtx_ok t) ‹_›
  · exact absurd (refined_eq t e).symm ‹_›

/-- The canonical parser rejects `waxTree`: it needs exactly one top-level `(module …)`. -/
theorem parseCanonical_none (p : CanonicalPolicy) (t : IntType) (e : OpTree) :
    parseCanonicalWith? p (waxTree t e) = none := by
  unfold parseCanonicalWith? parseModule?
  rw [waxTree, toList?_listOf]
  rfl

theorem parseSupported_waxTree (t : IntType) (e : OpTree) :
    parseSupported? (waxTree t e) = some (treeMod t (e.code t)) := by
  unfold parseSupported?
  rw [parseCanonical_none]
  exact module_wax t e

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxModule
