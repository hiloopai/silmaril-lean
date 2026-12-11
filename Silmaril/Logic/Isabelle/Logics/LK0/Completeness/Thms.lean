module

public import Silmaril.Logic.Isabelle.Logics.LK0.Completeness.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Completeness.Sequent
import Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Completeness.External

/-! # Exact first-order comparison for LK0 with no external judgments -/

public section

namespace Silmaril.Logic.Isabelle.Logics.LK0

open Consequence.FirstOrder

/-- The end judgment is ordinary native syntax. Intermediate LK0 proofs can
use the full foundation, including descriptions and reflection. -/
theorem nd_derives_iff (j : ND.Seq signature) :
    (ND.system signature).derives [] j ↔ FirstOrder.system.derives [] (Native.judgment j) :=
  ⟨fun d => of_nd d, fun d => ND.complete j fun M => (Native.validIn M j).mp
    (Consequence.DerivationSystem.derives_soundFor FirstOrder.locallySound _ _ d M (by simp [Consequence.listSat]))⟩

theorem nd_iff_pure (j : ND.Seq signature) :
    (ND.system signature).derives [] j ↔
      (logic.{0} axioms).Derives Ground.signature ∅ (sentence (Native.judgment j)) :=
  (nd_derives_iff j).trans (Ground.derives_empty_iff FirstOrder.system FirstOrder.code _)

variable {k : ℕ} (h e : List (Formula k))

theorem Native.ordinary_assertion :
    ordinary (assertion h e) ↔ ∀ p ∈ h ++ e, ordinary p :=
  Proofs.Logic.Isabelle.Logics.LK0.Completeness.ordinary_assertion h e

theorem Native.holds_assertion (M : Model) (ρ : Fin k → M.carrier) :
    (assertion h e).eval M ρ ↔ Holds (Expr.eval M ρ) (h, e) :=
  Proofs.Logic.Isabelle.Logics.LK0.Completeness.holds_assertion h e M ρ

variable (ho : Native.ordinary (Native.assertion h e))

theorem Native.valid_readSequent (M : Model) :
    (readSequent h e ho).ValidIn M ↔ FirstOrder.sat M (FirstOrder.seq [] h e) :=
  Proofs.Logic.Isabelle.Logics.LK0.Completeness.valid_readSequent h e ho M

include ho in
theorem proves_iff_valid : proves [] h e ↔ ∀ M, FirstOrder.sat M (FirstOrder.seq [] h e) :=
  ⟨fun d M => Consequence.DerivationSystem.derives_soundFor FirstOrder.locallySound _ _ d M
      (by simp [Consequence.listSat]), Proofs.Logic.Isabelle.Logics.LK0.Completeness.complete h e ho⟩

/-- Arbitrarily many formulas on each side. No external judgments or local Pure premises. -/
theorem pure_iff_readSequent :
    (logic.{0} axioms).Derives Ground.signature ∅ (sentence (FirstOrder.seq [] h e)) ↔
      (ND.system signature).derives [] (Native.readSequent h e ho) :=
  (Ground.derives_empty_iff FirstOrder.system FirstOrder.code _).symm.trans
    ((proves_iff_valid h e ho).trans ((forall_congr' (Native.valid_readSequent h e ho)).symm.trans
      (ND.derives_iff_validIn (Native.readSequent h e ho)).symm))

theorem Native.shift_external : FirstOrder.system.derives [judgment atZero] (judgment atOne) :=
  Proofs.Logic.Isabelle.Logics.LK0.Completeness.shift_external

theorem Native.scope_obstruction : ¬ (ND.system signature).derives [atZero] atOne :=
  Proofs.Logic.Isabelle.Logics.LK0.Completeness.scope_obstruction

end Silmaril.Logic.Isabelle.Logics.LK0
