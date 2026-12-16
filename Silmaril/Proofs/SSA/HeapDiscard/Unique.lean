module

public import Silmaril.SSA.HeapDiscard.Defs

/-! # The only restricted success at the separating unit -/

public section

namespace Silmaril.SSA.HeapLocal.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice

variable {A H : Type} [DecidableEq A] [NomSepAlg A H] [Store A H] [Infinite A]

theorem unit_outcome {b : Bool} (a : T b (HeapSlice.unit A H)) :
    a = relinquish b a.heap ∨ b = true ∧ a.run = Out.fail := by
  rcases a with ⟨h, o, valid⟩
  cases valid with
  | success B x _ =>
    left
    refine Local.ext ?_ ?_
    · rfl
    change Out.ok B x = Out.ok (𝔸 := A) ∅ x
    have hs : supp (𝔸 := A) x ⊆ ∅ := supp_subset (fun _ _ => rfl)
    exact congrArg Sum.inl (Res.mk_congr fun a ha => (Finset.notMem_empty a (hs ha)).elim)
  | failure hb => exact .inr ⟨hb, rfl⟩

end Silmaril.SSA.HeapLocal.Proofs
