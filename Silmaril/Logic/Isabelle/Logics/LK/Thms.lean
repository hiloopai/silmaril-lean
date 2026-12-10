module

public import Silmaril.Logic.Isabelle.Logics.LK.Defs
public import Silmaril.Logic.Isabelle.Logics.LK.Agreement.Thms
import Silmaril.Proofs.Logic.Isabelle.Logics.LK.Boundary

/-! # LK and its exact ground, first-order and natural-deduction comparisons -/

public section

namespace Silmaril.Logic.Isabelle.Logics.LK

open Consequence.FirstOrder
open Institution.Examples
universe u

theorem modelExpansive : fromNative.{u}.ModelExpansive :=
  Ground.modelExpansive system code

theorem derives_iff (γ : List Judgment) (j : Judgment) :
    system.derives γ j ↔
      (logic.{0} axioms).Derives Ground.signature (sentence '' {p | p ∈ γ}) (sentence j) :=
  Ground.derives_iff system code γ j

theorem sat_expand (m : LK0.Model) (j : Judgment) :
    ((rooms.{u} axioms).obj Ground.signature).Sat (expand m) (sentence j) ↔ sat m j :=
  Ground.concrete_iff code locallySound m j

theorem of_nd {γ : List (ND.Seq LK0.signature)} {j}
    (d : (ND.system LK0.signature).derives γ j) :
    system.derives (γ.map LK0.Native.judgment) (LK0.Native.judgment j) :=
  of_lk0 (LK0.of_nd d)

theorem nd_iff (m : LK0.Model) (j : ND.Seq LK0.signature) :
    ((rooms.{u} axioms).obj Ground.signature).Sat (expand m) (sentence (LK0.Native.judgment j)) ↔
      j.ValidIn m :=
  (sat_expand m _).trans (LK0.Native.validIn m j)

theorem fol_iff (m : LK0.Model) (j : FOL.Seq) :
    ((rooms.{u} axioms).obj Ground.signature).Sat (expand m)
      (sentence (LK0.Native.judgment j.toUFOL)) ↔ j.ValidIn (FOL.models m) :=
  (nd_iff m _).trans (FOL.validIn_toUFOL m j)

theorem ufol_iff (m : LK0.Model) (p : UFOL.Sentence LK0.signature) :
    ((rooms.{u} axioms).obj Ground.signature).Sat (expand m)
      (sentence (LK0.Native.judgment ⟨0, [], p⟩)) ↔ (UFOL.institution.obj LK0.signature).Sat m p := by
  rw [nd_iff]
  change (∀ ρ, (∀ q ∈ [], UFOL.Formula.Holds m q ρ) → UFOL.Formula.Holds m p ρ) ↔
    UFOL.Formula.Holds m p Fin.elim0
  simp [Subsingleton.elim (finZeroElim : Fin 0 → m.carrier) Fin.elim0]

namespace Boundary

theorem discharged : system.derives [prem] concl :=
  Proofs.Logic.Isabelle.Logics.LK.discharged

theorem not_discharged : ¬ LK0.FirstOrder.system.derives [prem] concl :=
  Proofs.Logic.Isabelle.Logics.LK.not_discharged

theorem invalid_capture : ¬ sat (model true) capture :=
  Proofs.Logic.Isabelle.Logics.LK.invalid_capture

theorem cannot_capture : ¬ system.derives [] capture :=
  fun h => invalid_capture (Consequence.DerivationSystem.derives_soundFor locallySound _ _ h
    (model true) (by simp [Consequence.listSat]))

end Boundary

/-- The distinction is witnessed by a derivation with an external premise. -/
theorem lk0_lt : LK0.axioms < axioms :=
  lt_of_le_of_ne (Ground.axioms_le inclusion (fun _ => rfl))
    (fun h => Boundary.not_discharged ((LK0.derives_iff _ _).mpr
      (h.symm ▸ (derives_iff _ _).mp Boundary.discharged)))

theorem axioms_ne_bot : axioms ≠ ⊥ :=
  ne_bot_of_gt (lt_of_le_of_lt bot_le lk0_lt)

end Silmaril.Logic.Isabelle.Logics.LK
