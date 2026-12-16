module

public import Silmaril.SSA.FiniteConsequence.Evaluation

/-! # A common counted simulation for the original and rewritten loops -/

public section

namespace Silmaril.Proofs.SSA.FiniteConsequence

open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA
open Silmaril.SSA.SameBaseConsequence.Orbit Silmaril.SSA.FiniteConsequence.Freeze
open Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

universe u
variable {K : IndexedElgotFreyd.{u} (Type u)} (I : Interp signature K)

theorem along_of_invariant (r : Representation K.toIndexedFreyd)
    (h : (categorical (Type u)).Sat ⟨K, I⟩ invariant) :
    K.reidx (along I) (I.interp (call current)) = K.reidx (along I) (I.interp (call initial)) := by
  have e := congrArg r.encode ((sat_invariant I).mp h)
  rw [call_eval, call_eval, r.encode_reidx, r.encode_reidx] at e
  simp only [successor, current, Interp.interpP, Interp.var_z] at e
  let F := r.encode (I.eop ())
  have same (a : I.ty state) : F (I.pop Op.next a) = F a :=
    congrArg (fun t : I.ctx [state] ⟶ r.obj (I.ty reply) => t (PUnit.unit,a)) e
  have every (n : ℕ) (d : PUnit.{u+1}) : F (I.interpP (numeral n) d) = F (I.pop Op.start d) := by
    induction n with
    | zero => rw [numeral, Interp.interpP]; rfl
    | succ n ih =>
      rw [numeral, Interp.interpP]
      exact (same _).trans ih
  apply r.encode_injective
  simp only [call_eval, r.encode_reidx, current, initial, Interp.interpP, Interp.var_z]
  apply ConcreteCategory.hom_ext
  rintro ⟨d, n⟩
  exact every n.down d

private def tick (n : Count.{u}) : Count.{u} := ⟨n.down + 1⟩

private def counted (x : Argument) : K.Hom (PUnit.{u+1} × Count.{u}) (PUnit.{u+1} ⊕ Count.{u}) :=
  K.bind (K.reidx (along I) (I.interp (call x))) (K.pure (route (Y := I.ty state) tick))

private theorem simulate (x : Argument) :
    K.iter (counted I x) = K.reidx (along I) (K.iter (I.interp (body x))) := by
  apply K.iter_unif (enumerate I)
  rw [← along, body_eval, K.reidx_bind, counted, K.bind_assoc, K.case_pure, K.reidx_pure,
    K.pure_bind, K.reidx_pure, K.reidx_pure]
  apply congrArg (fun w => K.bind _ (K.pure w))
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨d, n⟩, a | b⟩
  · rfl
  · change Sum.inr (α := PUnit.{u+1}) (I.interpP (numeral (n.down + 1)) d) =
      Sum.inr (I.pop Op.next (I.interpP (numeral n.down) d))
    rw [numeral, Interp.interpP]
    rfl

theorem rewrite_of_along
    (h : K.reidx (along I) (I.interp (call current)) = K.reidx (along I) (I.interp (call initial))) :
    (categorical (Type u)).Sat ⟨K, I⟩ rewrite := by
  rw [sat_rewrite, program_eval, program_eval]
  have eq : counted I current = counted I initial := by rw [counted, counted, h]
  have it := (simulate I current).symm.trans ((congrArg K.iter eq).trans (simulate I initial))
  let zero : PUnit.{u+1} ⟶ PUnit.{u+1} × Count.{u} := ↾fun d => (d, ⟨0⟩)
  have start := congrArg (K.reidx zero) it
  rw [K.reidx_reidx, K.reidx_reidx] at start
  exact start

end Silmaril.Proofs.SSA.FiniteConsequence
