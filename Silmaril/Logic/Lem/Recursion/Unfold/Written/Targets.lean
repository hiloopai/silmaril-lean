module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Thms
public import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Thms

/-! # Written arms and the guarded target equations at the pinned imports -/

public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written
open Core Library.Lists
variable (isa : Bool) (h : Header (world isa) (scope isa) binding)
  (cons : ∀ σ, runtime isa _ h.sym σ = List.cons)

include cons in
/-- Even an oracle that violates the recursive equation yields the
same one-step value as the original, independently elaborated term. -/
theorem checked_step (δ : TyEnv 2) (g : Candidate isa δ) (f : Producer isa δ) (x : State δ) :
    value h (variant isa).law (runtime isa) δ g f x = step isa δ g f x :=
  (value_eq h (variant isa).law (runtime isa) cons δ g f x).trans (Unfold.step_eq isa δ g f x).symm

include cons in
theorem targets_iff (g : Family isa) :
    letI := types isa
    ClosedTargets (sides isa) (onDomain isa g) ↔ Guarded h (variant isa).law (runtime isa) g :=
  (Unfold.targets_iff isa g).trans (guarded_iff h (variant isa).law (runtime isa) cons g).symm

include cons in
/-- The installed function satisfies the written equation at each
accessible seed, independently of the off-domain supply. -/
theorem linked {other : Unfoldr.Outside} (v : Unfoldr.Supply other) :
    Guarded h (variant isa).law (runtime isa) (Unfoldr.value isa v).apply :=
  (targets_iff isa h cons _).mp (Unfoldr.targets isa v)

include cons in
theorem repeat_ne (δ : TyEnv 2) (g : Candidate isa δ) (x : State δ) :
    g (repeatState isa δ) x ≠ value h (variant isa).law (runtime isa) δ g (repeatState isa δ) x :=
  fun eq => Unfold.repeat_ne isa δ g x (eq.trans (checked_step isa h cons δ g _ x))

end Silmaril.Logic.Lem.Recursion.Unfold.Written
