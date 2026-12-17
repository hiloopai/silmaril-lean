module

public import Silmaril.SSA.RARelease.Sequence.Thms

/-!
# Locating actions on interrupted RA chronicles

New comparison for Neel Krishnaswami's *ssa-v2*, §9.5, with the concrete
trace model of Yotam Dvir, Ohad Kammar and Ori Lahav (ESOP 2024).
-/

@[expose] public section

namespace SSA.RAInterference

open RADKL RARelease.Sequence

variable {n : ℕ} {V X : Type}

/-- Place the actions of a decision tree on a chronicle. A transition
may host several actions. Moving to the next transition requires that
all local additions at this one have been accounted for. A release
can publish a larger view, which bounds *subsequent* reads from below.
Use with `Trace.Valid` to constrain growth and occupied segments. -/
inductive Placed (w : View n) (x : X) :
    Prog n V X → View n → List (Transition n V) → Prop
  | done {a} (le : a ≤ w) : Placed w x (.ret x) a []
  | skip {p a μ xs} (next : Placed w x p a xs) : Placed w x p a ((μ, μ) :: xs)
  | get {a μ ρ xs k} (m : Msg n V) (hit : m ∈ μ) (can : a m.loc ≤ m.time)
      (next : Placed w x (k m.val) (a ⊔ m.view) ((μ, ρ) :: xs)) :
      Placed w x (.get m.loc k) a ((μ, ρ) :: xs)
  | put {a μ ρ xs k} (m : Msg n V) (new : m ∉ μ) (le : a ≤ m.view)
      (next : Placed w x k m.view ((extend μ m, ρ) :: xs)) :
      Placed w x (.put m.loc m.val k) a ((μ, ρ) :: xs)

end SSA.RAInterference
