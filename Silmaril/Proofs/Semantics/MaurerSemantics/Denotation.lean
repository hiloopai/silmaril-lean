module

public import Silmaril.Semantics.MaurerSemantics.Defs
import Silmaril.Semantics.Relational.UB.WP.Thms
import Silmaril.Semantics.MaurerWP.Thms

public section

namespace Silmaril.Semantics.MaurerSemantics.Proofs

open MaurerWP Silmaril.Relational.UB
variable {α σ : Type*} (m : Model α σ)

theorem denote_eq (w : List α) (s : σ) : denote m w s = result (run m w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    cases h : m a s <;> simp [denote, run_cons, h, result, ih]

theorem wp_iff (w : List α) (Q : σ → Prop) (s : σ) :
    Catastrophic.wp Q (denote m w s) ↔ wp m w Q s := by
  cases h : run m w s <;> simp [denote_eq, result, wp, h]

theorem submodel_iff_le (n : Model α σ) :
    Submodel m n ↔ ∀ w s, denote n w s ≤ denote m w s := by
  constructor
  · intro h w s
    cases e : run m w s with
    | none => simp [denote_eq, e, result]
    | some t => simp [denote_eq, e, h.run e]
  · intro h
    apply (submodel_iff_wp m n).mpr
    intro w Q s pre
    exact (wp_iff n w Q s).mp (Catastrophic.wp_of_le (h w s) ((wp_iff m w Q s).mpr pre))

end Silmaril.Semantics.MaurerSemantics.Proofs
