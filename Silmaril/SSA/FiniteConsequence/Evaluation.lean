module

public import Silmaril.SSA.FiniteConsequence.Rewrite

/-! # Denotations in an arbitrary Set background -/

@[expose] public section

namespace Silmaril.SSA.FiniteConsequence.Freeze

open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA
open Silmaril.SSA.SameBaseConsequence.Orbit

universe u
variable {K : IndexedElgotFreyd.{u} (Type u)} (I : Interp signature K)

theorem call_eval (x : Argument) : I.interp (call x) = K.reidx (I.interpP x) (I.eop ()) := by
  simp only [call, Interp.interp, Interp.interp_up, IndexedFreyd.pure_bind, IndexedFreyd.reidx_reidx,
    lift_snd]

theorem sat_invariant :
    (categorical (Type u)).Sat ⟨K, I⟩ invariant ↔ I.interp (call successor) = I.interp (call current) :=
  Iff.rfl

theorem sat_rewrite :
    (categorical (Type u)).Sat ⟨K, I⟩ rewrite ↔ I.interp (program current) = I.interp (program initial) :=
  Iff.rfl

/-- The counted simulation uses the same reply type but a different
state space. Both versions ignore the payload on the right. -/
def route {X Y : Type u} (f : X → X) :
    (PUnit.{u+1} × X) × (PUnit.{u+1} ⊕ Y) ⟶ PUnit.{u+1} ⊕ X :=
  ↾fun p => Sum.elim Sum.inl (fun _ => Sum.inr (f p.1.2)) p.2

theorem branch_eval : I.interpP branch = route (Y := I.ty state) (I.pop Op.next) := by
  simp only [branch, Interp.interpP, Interp.var_z, Interp.var_s]
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨d, a⟩, b | c⟩ <;> rfl

theorem body_eval (x : Argument) :
    I.interp (body x) = K.bind (I.interp (call x)) (K.pure (route (Y := I.ty state) (I.pop Op.next))) := by
  rw [body, Interp.interp, Interp.interp_up, branch_eval]

theorem program_eval (x : Argument) :
    I.interp (program x) = K.reidx (input I 0) (K.iter (I.interp (body x))) := by
  rw [program, Interp.interp, Interp.interp_up, K.pure_bind]
  rfl

end Silmaril.SSA.FiniteConsequence.Freeze
