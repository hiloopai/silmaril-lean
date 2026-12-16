module

public import Silmaril.SSA.AssertionIdeas.State.Defs
import Silmaril.Proofs.SSA.AssertionIdeas.State.Thms

/-! # The original powerset interpretation satisfies the abstract guard rules -/

public section
namespace Silmaril.SSA.AssertionIdeas.State

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionIdeas.State
open Silmaril.SSA.AssertionPowerset Silmaril.Relational.UB
open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA _root_.SSA.Distributive

universe u w
variable {H S D A B : Type u} (view : S → H) {p : Set (D × H)} {f g : D → Beh S A}

theorem act_eq : act view p f = act view p g ↔ ∀ d s, (d, view s) ∈ p → f d s = g d s :=
  Proofs.SSA.AssertionIdeas.State.act_eq view

theorem act_bind (p : Set (D × H)) (f : D → Beh S A) (g : D × A → Beh S B) :
    (model S).bind (act view p f) g = act view p ((model S).bind f g) :=
  Proofs.SSA.AssertionIdeas.State.act_bind view p f g

/-- An invariant guard can be inserted even when the body may fault.
Only preservation by defined back edges is needed. -/
theorem invariant (p : Set ((D × A) × H)) (f : D × A → Beh S (B ⊕ A))
    (h : act view p f = act view p ((model S).bind f ((model S).case
      ((model S).pure (snd (D ⊗ A) B ≫ inl B A))
      (act view ((tests H).pull (fst D A ▷ A) p) ((model S).pure (snd (D ⊗ A) A ≫ inr B A)))))) :
    act view p ((model S).iter f) = act view p ((model S).iter (act view p f)) :=
  Proofs.SSA.AssertionIdeas.State.invariant view p f h

/-- Arbitrary instruction interpretations. The identity view recovers the
original model. A smaller observation alphabet allows private state. -/
@[expose] noncomputable def stateModel {Op : Type u → Type u → Type u}
    (inst : ∀ {D A}, Op D A → D → Beh S A) : Abstract.Model (tests H) Op where
  K := model S
  call i := inst i
  gate := act view
  top _ := funext fun d => funext fun s => ite_eq_left (Set.mem_univ (d, view s))
  meet _ _ _ := funext fun _ => guard_inter _ _ _
  empty _ _ := (act_eq view).mpr fun _ _ h => h.elim
  union _ _ _ _ hp hq := (act_eq view).mpr fun d s h =>
    h.elim ((act_eq view).mp hp d s) ((act_eq view).mp hq d s)
  witness _ _ _ h := (act_eq view).mpr fun d s ⟨a, m⟩ => (act_eq view).mp h (d, a) s m
  subst _ _ f := (act_eq view).mpr fun _ s h => congrArg (fun a => f a s) h
  reidx_gate _ _ _ := rfl
  gate_bind := act_bind view
  invariant := invariant view

end Silmaril.SSA.AssertionIdeas.State
