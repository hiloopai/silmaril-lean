module

public import Silmaril.Logic.Isabelle.Logics.LK.UFOL.Thms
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

theorem of_nd {γ : List (ND.Seq LK0.signature)} {j}
    (d : (ND.system LK0.signature).derives γ j) :
    system.derives (γ.map LK0.Native.judgment) (LK0.Native.judgment j) :=
  of_lk0 (LK0.of_nd d)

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
