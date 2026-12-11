module

public import Silmaril.Logic.Lem.Recursion.Unfold.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Unfold.Domain
import Silmaril.Proofs.Logic.Lem.Recursion.Unfold.Body

/-! # Exactly which instances of the open right-hand side can hold -/

public section
namespace Silmaril.Logic.Lem.Recursion.Unfold
open Core
variable {A B : Type} (p : A → Option (B × A))

theorem collect_trace (x : A) (h : Acc (Follows p) x) : Trace p x (collect p x h) :=
  Proofs.collect_trace p x h

theorem Trace.unique {x : A} {ys zs : List B} (a : Trace p x ys) (b : Trace p x zs) : ys = zs :=
  Proofs.unique p a b

theorem domain_iff (x : A) : Acc (Follows p) x ↔ ∃ ys, Trace p x ys :=
  ⟨fun h => ⟨_, collect_trace p x h⟩, fun ⟨_, t⟩ => Proofs.accessible p t⟩

variable (isa : Bool) (δ : TyEnv 2) (g : Candidate isa δ) (f : Producer isa δ)

theorem rejected : Lem.Standard.linkSources (target isa) sources =
    .error ⟨binding.body.span, "expected a parameter match with nil then cons"⟩ :=
  Proofs.rejected isa

/-- One unfolding of the actual checked term, including the allocated
constructor tests, pair projections and scoped cons. -/
theorem step_eq (x : State δ) :
    step isa δ g f x = (next isa δ f x).elim [] (fun q => q.1 :: g f q.2) :=
  Proofs.step_eq isa δ g f x

/-- The original equations restricted to accessible states characterize
exactly the terminating runs. They impose no other constraints. -/
theorem guarded_iff :
    (∀ x, Acc (Follows (next isa δ f)) x → g f x = step isa δ g f x) ↔
    (∀ x ys, Trace (next isa δ f) x ys → g f x = ys) := by
  simp only [step_eq]
  exact Proofs.guarded_iff _ _

theorem solution_eq {x : State δ} {ys : List (Item δ)}
    (t : Trace (next isa δ f) x ys) : solution isa δ g f x = ys :=
  Proofs.complete_eq _ (g f) t

theorem solution_outside {x : State δ} (h : ¬ Acc (Follows (next isa δ f)) x) :
    solution isa δ g f x = g f x := by
  unfold solution complete
  rw [dite_eq_right h]

theorem solution_step (x : State δ) (h : Acc (Follows (next isa δ f)) x) :
    solution isa δ g f x = step isa δ (solution isa δ g) f x :=
  (guarded_iff isa δ _ f).mpr (fun _ _ t => solution_eq isa δ g f t) x h

/-- Existence at one producer is equivalent to termination at all its states.
The reverse certificate measures the lengths of the alleged outputs. -/
theorem wellFounded_iff :
    WellFounded (Follows (next isa δ f)) ↔ ∃ u : Candidate isa δ, ∀ x, u f x = step isa δ u f x :=
  ⟨fun h => ⟨solution isa δ (fun _ _ => []), fun x => solution_step isa δ _ f x (h.apply x)⟩,
    fun ⟨u, h⟩ => Proofs.wf_of_eq _ (u f) (fun x => (h x).trans (step_eq isa δ u f x))⟩

/-- An implementation at a certified producer coincides with the executable recursion. -/
theorem certified_iff (wf : WellFounded (Follows (next isa δ f))) :
    (∀ x, g f x = step isa δ g f x) ↔ ∀ x, g f x = collect (next isa δ f) x (wf.apply x) :=
  Proofs.certified_iff isa δ g f wf

theorem repeat_ne (x : State δ) :
    g (repeatState isa δ) x ≠ step isa δ g (repeatState isa δ) x :=
  Proofs.repeat_ne isa δ g x

theorem repeat_outside (x : State δ) : ¬ Acc (Follows (next isa δ (repeatState isa δ))) x :=
  fun a => repeat_ne isa δ _ x (solution_step isa δ (fun _ _ => []) (repeatState isa δ) x a)

/-- Every type assignment has a counterexample, even at singleton carriers. -/
theorem no_fixed_point : g ≠ step isa δ g :=
  fun h => repeat_ne isa δ g (δ 0).point (congrFun (congrFun h _) _)

end Silmaril.Logic.Lem.Recursion.Unfold
