module

public import Silmaril.Logic.Lem.Recursion.Unfold.Thms

/-! # Specializing the checked unfold to a polymorphic list traversal -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Map
open Core

/-- Distinct state and item types. The initial state may be the empty list. -/
def env (A : Type) (B : HOL.Pointed) : TyEnv 2 := Fin.cases ⟨List A, []⟩ (fun _ => B)

variable (isa : Bool) {A : Type} (B : HOL.Pointed) (f : A → B.carrier)

def produce : Producer isa (env A B) :=
  fun xs => rep (variant isa) (env A B) (match (show List A from xs) with
    | [] => none
    | y :: ys => some (f y, ys))

theorem trace (xs : List A) : Trace (next isa (env A B) (produce isa B f)) xs (xs.map f) := by
  induction xs with
  | nil => exact .stop ((rep (variant isa) (env A B)).symm_apply_apply none)
  | cons x xs ih => exact .emit ((rep (variant isa) (env A B)).symm_apply_apply (some (f x, xs))) ih

theorem wf : WellFounded (Follows (next isa (env A B) (produce isa B f))) :=
  ⟨fun xs => (domain_iff _ xs).mpr ⟨_, trace isa B f xs⟩⟩

/-- Run the producer through the nominal Maybe view and certified recursion. -/
def run (xs : List A) : List B.carrier :=
  collect (next isa (env A B) (produce isa B f)) xs ((wf isa B f).apply xs)

theorem run_eq (xs : List A) : run isa B f xs = xs.map f :=
  Trace.unique _ (collect_trace ..) (trace isa B f xs)

/-- The specialized executable satisfies the original checked source equation. -/
theorem run_step (xs : List A) :
    run isa B f xs = step isa (env A B) (fun _ => run isa B f) (produce isa B f) xs :=
  (certified_iff isa _ (fun _ => run isa B f) _ (wf isa B f)).mpr (fun _ => rfl) xs

/-- Every agreeing guarded interpretation implements the usual polymorphic map. -/
theorem target_value (g : Family isa) (h : @ClosedTargets (types isa) _ _ _ _ (sides isa) (onDomain isa g))
    (xs : List A) : g (env A B) (produce isa B f) xs = xs.map f :=
  (targets_iff isa g).mp h _ _ _ _ (trace isa B f xs)

end Silmaril.Logic.Lem.Recursion.Unfold.Map
