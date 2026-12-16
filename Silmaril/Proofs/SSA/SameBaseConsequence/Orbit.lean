module

public import Silmaril.SSA.SameBaseConsequence.Enumeration

/-! # Uniformity along the orbit of the pure transition -/

public section

namespace Silmaril.Proofs.SSA.SameBaseConsequence

open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA
open Silmaril.SSA.SameBaseConsequence.Orbit Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

universe u
variable {K : IndexedElgotFreyd.{u} (Type u)} (I : Interp signature K)

private def countStep : PUnit.{u+1} × Count.{u} ⟶ PUnit.{u+1} ⊕ Count.{u} :=
  ↾fun p => Sum.inr ⟨p.2.down + 1⟩

private theorem simulate (b : K.Hom (I.ctx [state]) (I.ty reply))
    (h : K.reidx (along I) b = K.reidx (along I) (K.pure (I.interpP advance))) :
    K.iter (K.pure countStep) = K.reidx (along I) (K.iter b) := by
  apply K.iter_unif (enumerate I)
  rw [K.case_pure, K.pure_bind, K.reidx_pure, ← along, h, K.reidx_pure]
  apply congrArg K.pure
  apply ConcreteCategory.hom_ext
  rintro ⟨d, n⟩
  simp only [advance, Interp.interpP, Interp.var_z]
  change Sum.inr (α := PUnit.{u+1}) (I.interpP (numeral (n.down + 1)) d) =
    Sum.inr (I.pop Op.next (I.interpP (numeral n.down) d))
  rw [numeral, Interp.interpP]
  rfl

theorem sat_of_along
    (h : K.reidx (along I) (I.interp step) = K.reidx (along I) (K.pure (I.interpP advance))) :
    (categorical (Type u)).Sat ⟨K, I⟩ conclusion := by
  apply (sat_conclusion I).mpr
  let start : PUnit.{u+1} ⟶ PUnit.{u+1} × Count.{u} := ↾fun d => (d, ⟨0⟩)
  have eq := congrArg (K.reidx start) ((simulate I _ h).symm.trans (simulate I _ rfl))
  rw [K.reidx_reidx, K.reidx_reidx] at eq
  exact eq

theorem along_of_tests (r : Representation K.toIndexedFreyd)
    (h : ∀ n, (categorical (Type u)).Sat ⟨K, I⟩ (test n)) :
    K.reidx (along I) (I.interp step) = K.reidx (along I) (K.pure (I.interpP advance)) := by
  apply r.encode_injective
  rw [r.encode_reidx, r.encode_reidx]
  apply ConcreteCategory.hom_ext
  rintro ⟨d, n⟩
  have eq := congrArg r.encode ((sat_test I n.down).mp (h n.down))
  rw [r.encode_reidx, r.encode_reidx] at eq
  exact congrArg (fun f : PUnit.{u+1} ⟶ r.obj (I.ty reply) => f d) eq

end Silmaril.Proofs.SSA.SameBaseConsequence
