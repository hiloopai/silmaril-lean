module

public import Silmaril.Logic.Isabelle.Logics.FOL.Comparison.Thms
public import Silmaril.Logic.Isabelle.Logics.LK.UFOL.Thms
public import Silmaril.Logic.Isabelle.Logics.LK.Agreement.Thms
public import Silmaril.Logic.Isabelle.Logics.LK.Completeness.Thms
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

/-- Exact recovery of UFOL syntax via the native Isabelle/FOL readback. -/
theorem recover {k} (p : UFOL.Formula LK0.signature k) :
    (FOL.Formula.toUFOL (LK0.Native.read (LK0.Native.formula p) (LK0.Native.ordinary_formula p))) = p := by
  rw [LK0.Native.read_formula, FOL.to_ofUFOL]

theorem of_fol {γ : List FOL.Seq} {j} (d : FOL.system.derives γ j) :
    system.derives ((γ.map FOL.Seq.toUFOL).map LK0.Native.judgment)
      (LK0.Native.judgment j.toUFOL) :=
  of_nd (FOL.toUFOL_derives d)

/-- Agreement of the two Pure presentations on the native Boolean basis. -/
theorem fol_pure_iff {g : List Agreement.Sentence} {p : Agreement.Sentence}
    (hg : ∀ a ∈ g, Agreement.Propositional a) (hp : Agreement.Propositional p) :
    (logic.{0} FOL.axioms).Derives Ground.signature ∅
      (FOL.sentence (FOL.Seq.ofUFOL ⟨0, g, p⟩)) ↔
    (logic.{0} axioms).Derives Ground.signature ∅ (sentence (Agreement.translated g p)) :=
  (Ground.derives_empty_iff FOL.system FOL.code _).symm.trans
    ((FOL.derives_ofUFOL_iff [] _).trans (Agreement.nd_iff_pure hg hp))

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
