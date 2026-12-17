module

public import Silmaril.SSA.CASMany.Fork.Defs
import Silmaril.Proofs.SSA.CASMany.Fork

public section
namespace SSA.CASMany

open RAV Silmaril.SSA.MixedSCBounds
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

/-- Actual counted exits from one thread with an initialized location.
Both machines can use the same fresh names and return any old value. -/
theorem fork_returns (n j : ℕ) (hj : j < n + 1) (frame : Mem A) (V : RA.View A) (t : ℕ) (ht : 0 < t) :
    let σ := St.init (spawn l n)
    let P := V.set l t
    let m := frame.insert l ⟨Hist.one t ht (.num 0, P)⟩
    let h := (erase frame).set l (.num 0)
    let k := n + triangular (n + 1)
    ∃ B U z, RPoolExitsN9BA (Atomic.mach A) k (σ, Views.init P) m B (.num j) U z ∧
      (strong A).PoolExitsN k σ h B (.num j) (erase z) ∧ erase z = (erase frame).set l (.num (n + 1)) :=
  Proofs.fork_returns l n j hj frame V t ht

end SSA.CASMany
