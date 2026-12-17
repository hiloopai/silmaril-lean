module

public import Silmaril.SSA.RAInterference.Thms

/-! Interrupted operational evaluation for Neel Krishnaswami's
*ssa-v2* §9.5 comparison with Dvir, Kammar and Lahav. -/

@[expose] public section

namespace SSA.RAInterference

open RADKL RARelease.Sequence

variable {n : ℕ} {V X : Type}

/-- An acquire joins the published view and a release publishes exactly the
updated view. Arbitrary environment growth between transitions is constrained
by trace validity. Only the closing delimiter may overestimate the final view. -/
inductive Executes (w : View n) (x : X) :
    Prog n V X → View n → List (Transition n V) → Prop
  | stop {μ a} (le : a ≤ w) : Executes w x (.ret x) a [(μ, μ)]
  | skip {p a μ xs} (next : Executes w x p a xs) : Executes w x p a ((μ, μ) :: xs)
  | get {a μ ρ xs k} (m : Msg n V) (hit : m ∈ μ) (can : a m.loc ≤ m.time)
      (next : Executes w x (k m.val) (a ⊔ m.view) ((μ, ρ) :: xs)) :
      Executes w x (.get m.loc k) a ((μ, ρ) :: xs)
  | put {a μ ρ xs k} (m : Msg n V) (wr : Publishes μ a m)
      (next : Executes w x k m.view ((extend μ m, ρ) :: xs)) :
      Executes w x (.put m.loc m.val k) a ((μ, ρ) :: xs)

end SSA.RAInterference
