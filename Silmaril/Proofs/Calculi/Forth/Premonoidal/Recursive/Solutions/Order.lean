module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Solutions.Powerset.Defs
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Kleisli.Combinators

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive.Powerset.Proofs
open Typed Concrete CategoryTheory CategoryTheory.Limits
open scoped Elgot.Nondet

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A P T W N : Type} {S : Spec A P T} {sig : Signatures N T}
  {d : Dictionary A N P} {ws : Code A N P} {i j o : Shape T}
  (t : A → Bool) (h : Prefix S (StateT W SetM)) (b : Bodies S sig d)
  {ρ τ : Model.Names (layout S W) sig}

variable {p p' : (layout S W).Arrow i j} {q q' : (layout S W).Arrow j o}

theorem antisymm (hp : Below p p') (hq : Below p' p) : p = p' := by
  apply Kleisli.hom_ext
  apply ConcreteCategory.coe_ext
  funext x w
  exact Elgot.Nondet.ext (fun y => ⟨hp x w y, hq x w y⟩)

theorem comp (hp : Below p p') (hq : Below q q') : Below (p ≫ q) (p' ≫ q') := by
  intro x w y
  rw [Concrete.Proofs.comp_apply, Concrete.Proofs.comp_apply]
  simp only [StateT.run_bind, Elgot.Nondet.mem_bind_iff]
  rintro ⟨z, hz, hy⟩
  exact ⟨z, hp x w z hz, hq _ _ y hy⟩

theorem frame (hp : Below p p') (s : Shape T) :
    Below ((layout S W).frame s p) ((layout S W).frame s p') := by
  intro x w y
  rw [← Data.append_cut x, frame_append, frame_append]
  erw [StateT.run_map, StateT.run_map, ← bind_pure_comp, ← bind_pure_comp,
    Elgot.Nondet.mem_bind_iff, Elgot.Nondet.mem_bind_iff]
  rintro ⟨z, hz, hy⟩
  exact ⟨z, hp _ w z hz, hy⟩

theorem instantiate (inc : Included ρ τ) {n : N} (hp : CallType sig n i j) :
    Below ((layout S W).instantiate (ρ n) hp) ((layout S W).instantiate (τ n) hp) := by
  obtain ⟨e, ok, s, rfl, rfl⟩ := hp
  exact frame (inc n e ok) s

theorem code_mono (inc : Included ρ τ) (f : HasType S sig ws i o) :
    Below ((model t h).code ρ f) ((model t h).code τ f) := by
  induction f with
  | nil => exact fun _ _ _ hy => hy
  | cons w f ih =>
    apply comp _ ih
    cases w with
    | lit _ | prim _ => exact fun _ _ _ hy => hy
    | call hp => exact instantiate inc hp
    | branch ok l r =>
      intro x u y
      simp only [Model.instruction, branch_pop]
      split <;> first | exact instantiate inc l _ _ _ | exact instantiate inc r _ _ _

end Silmaril.Calculi.Forth.Premonoidal.Recursive.Powerset.Proofs
