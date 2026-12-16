module

public import Silmaril.SSA.MorphismCompleteness.Orbit
public import Silmaril.Proofs.SSA.MorphismCompleteness.ObservedControl

/-!
# All-partial C3 fails for the bare effect algebra

New results on Neel Krishnaswami's control rules in *ssa-v2* §6.4.
See `NOTICES/KrishnaswamiSSA` and the guide
`docs/projects/compilers/ssa-morphism-grades.md`.
-/

public section

namespace Silmaril.SSA.MorphismCompleteness.Counter.Proofs

open _root_.SSA Ref
open scoped Conservativity.Uniformity
open AssertionCompleteness (realize)
open AssertionFlowcharts.PureLoop (Control)
open AssertionFlowcharts.Partial (language)
open Grades (blind update loop orbit)

variable {Γ : Ctx sig} {l : sig.LTy} {L : LTyR model Γ l} {P : Assn model Γ}
    {A B : sig.Ty} {f : Tm sig .pure (A :: Γ) A} {g : Tm sig .pure (B :: Γ) B}
    {v : Tm sig .pure Γ A} {w : Tm sig .pure Γ B} {γ : model.env Γ}

private theorem finite_iff {X : Type} (F : X → X) (a : X) :
    Regular (fun x y => F x = y) (fun _ => False) a ↔
      (Set.range fun n => F^[n] a).Finite := by
  constructor
  · rintro ⟨U, hu, hx, h⟩
    apply hu.subset
    rintro x ⟨n, rfl⟩
    induction n with
    | zero => exact hx
    | succ n ih =>
      obtain ⟨_, hm, rfl⟩ := (h _ ih).resolve_left id
      change F^[n.succ] a ∈ U
      rwa [Function.iterate_succ_apply']
  · intro hu
    refine ⟨_, hu, ⟨0, rfl⟩, ?_⟩
    rintro x ⟨n, rfl⟩
    exact .inr ⟨_, ⟨n + 1, rfl⟩, (Function.iterate_succ_apply' ..).symm⟩

private theorem update_iff :
    (see (realize model (update (l := l) f v)) γ).marked ↔ (orbit model f v γ).Finite := by
  let F := fun a => model.val f (γ, a)
  let t : model.ty A → Obs (model.lab l ⊕ model.ty A) := fun a => Obs.ret (.inr (F a))
  have e : Obs.back t = fun a b => F a = b := by
    funext a b
    simp [t, Obs.back, Obs.ret]
  change ((Obs.iter t (model.val v γ)).bind Obs.ret).marked ↔ _
  rw [Obs.bind_ret]
  change Regular (Obs.back t) (fun _ => False) _ ↔ _
  rw [e]
  exact finite_iff F _

private theorem loop_mark : (see (realize model (loop (l := l) w)) γ).marked := by
  let t : model.ty B → Obs (model.lab l ⊕ model.ty B) := fun a => Obs.ret (.inr a)
  change ((Obs.iter t (model.val w γ)).bind Obs.ret).marked
  rw [Obs.bind_ret]
  exact ⟨{model.val w γ}, Set.finite_singleton _, rfl, fun a h => .inr ⟨a, h, rfl⟩⟩

/-- Every control equation between two such loops preserves finiteness
of the orbit at each admitted environment. The types may differ. -/
theorem finite_iff_of_control
    (d : Control specs (blind model) L (realize model (update f v)) (realize model (update g w)) P)
    (p : PUnit.unit ∈ P.sat γ) :
    (orbit model f v γ).Finite ↔ (orbit model g w γ).Finite := by
  rw [← update_iff (l := l), ← update_iff (l := l), preserves d.choose_spec γ p]

/-- A proof equating a changing loop with a stationary one forces a
finite orbit. There is no assumption on the proof's intermediate terms. -/
theorem finite_of_control
    (d : Control specs (blind model) L (realize model (update f v)) (realize model (loop w)) P)
    (p : PUnit.unit ∈ P.sat γ) : (orbit model f v γ).Finite := by
  rw [← update_iff (l := l), preserves d.choose_spec γ p]
  exact loop_mark

/-- At zero and successor the orbit is the entire infinite data sort. -/
theorem growing_orbit : orbit model next start .unit = Set.univ := by
  have h (n : ℕ) :
      (fun a => model.val next (.unit, a))^[n] (model.val start .unit) = Value.mk n := by
    induction n with
    | zero => simp only [Function.iterate_zero_apply, start, Model.val.eq_2]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [next, Model.val.eq_2, Model.val.eq_1, Model.var.eq_1]
  apply Set.eq_univ_of_forall
  exact fun x => ⟨x.num, h x.num⟩

/-- Neither structural rules nor indirect uses of the fix rules can
prove the closed equation in the blind algebra. -/
theorem not_control :
    ¬ Control specs (blind model) .top (realize model growing) (realize model stationary) .top := by
  intro d
  have fin := finite_of_control (f := next) (v := start) (w := .unit) (γ := .unit) d trivial
  rw [growing_orbit] at fin
  have inj : Function.Injective Value.mk := fun _ _ e => congrArg Value.num e
  exact Set.infinite_range_of_injective inj (fin.subset (Set.subset_univ _))

/-- Failure of the existing all-partial proposition, even with empty
context, no exits, no actions and trivial assertions. -/
theorem not_C3At : ¬ (language sig).C3At [] .top world specs (blind model) := by
  intro h
  exact not_control (h () growing stationary () ⟨trivial, trivial, trivial⟩
    ⟨trivial, trivial, trivial⟩ Counter.valid)

end Silmaril.SSA.MorphismCompleteness.Counter.Proofs
