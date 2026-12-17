module

public import Silmaril.SSA.CASMany.Fork.Defs
import Silmaril.Proofs.SSA.CASMany.Fork

public section
namespace SSA.CASMany

open RAV
variable {A : Type} [DecidableEq A] [Infinite A] (l : A)

/-- A common, actual fork prefix initializes n+1 workers on both pools.
The location already exists. Main takes all the fork steps first. -/
theorem forked (n : ℕ) (frame : Mem A) (V : RA.View A) (t : ℕ) (ht : 0 < t) :
    let σ := St.init (spawn l n)
    let P := V.set l t
    let m := frame.insert l ⟨Hist.one t ht (.num 0, P)⟩
    let h := (erase frame).set l (.num 0)
    ∃ B τ W, RAPath A n (σ, Views.init P) m B (τ, W) m ∧ SCPath A n σ h B τ h ∧
      τ.threads.card = n + 1 ∧ RState l τ.threads t frame (initial τ.threads) (τ, W) m :=
  Proofs.forked l n frame V t ht

end SSA.CASMany
