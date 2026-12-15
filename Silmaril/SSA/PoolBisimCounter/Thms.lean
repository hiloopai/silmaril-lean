module

public import Silmaril.SSA.PoolBisimCounter.Defs
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms
public import Silmaril.SSA.Krishnaswami.Ghost.Total.Thms
public import Silmaril.SSA.Krishnaswami.Seg.Res.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
import Silmaril.Proofs.SSA.PoolBisimCounter.Actions
import Silmaril.Proofs.SSA.PoolBisimCounter.Segments
import Silmaril.Proofs.SSA.PoolBisimCounter.Pools
import Silmaril.Proofs.SSA.PoolBisimCounter.Quotient

/-!
# Raw pool divergence does not descend to the resumption quotient

Neel Krishnaswami's *ssa-v2*, concurrent theorems (G4) and (P7), distinguishes
first-segment bisimulation from equality at a safe part. This new example
concerns the extension of the unmasked pool observations to all finitely
supported trees. The child violates the safety premise of (P7).
-/

public section

namespace Silmaril.SSA.PoolBisimCounter

open _root_.SSA Nom SepAlg
open scoped ProdAlg

/-! ## Machine and fork hypotheses -/

theorem w1 : NomSepAlg.W1 ℤ ℕ := Proofs.SSA.PoolBisimCounter.w1

theorem w2 : NomSepAlg.W2 ℤ ℕ := Proofs.SSA.PoolBisimCounter.w2

theorem equivariant (mode : Halt) : (machine mode).Equivariant :=
  Proofs.SSA.PoolBisimCounter.equivariant mode

theorem noInvent (mode : Halt) : (machine mode).NoInvent :=
  Proofs.SSA.PoolBisimCounter.noInvent mode

theorem localAct (mode : Halt) (a : sig.Act) : (machine mode).LocalAct a :=
  Proofs.SSA.PoolBisimCounter.localAct mode a

/-- The fault variant satisfies the no-blocking condition (I0). -/
theorem noBlock (a : sig.Act) (w : ℕ) : (machine .fault).step a w ≠ some ∅ :=
  Proofs.SSA.PoolBisimCounter.noBlock a w

theorem precise (φ : Unit) : Precise sem φ := Proofs.SSA.PoolBisimCounter.precise φ

theorem sem_smul (π : FinPerm ℤ) (φ : Unit) (p : Share) (hp : p ∈ sem φ) :
    π • p ∈ sem (π • φ) :=
  Proofs.SSA.PoolBisimCounter.sem_smul π φ p hp

theorem supported :
    Supports (∅ : Set ℤ) (spawn growing) ∧ Supports (∅ : Set ℤ) (spawn waiting) :=
  Proofs.SSA.PoolBisimCounter.supported

/-- The child has empty resources and its check faults without a frame. -/
theorem not_safe (mode : Halt) (parent : Thread) (D : Finset ℤ) (p : Share)
    (Q : Finset ℤ → Set (Unit × Share)) (Sp : Finset ℤ → Set Share) :
    ¬ (machine mode).SafeD sem Q Sp D (spawn parent) p :=
  Proofs.SSA.PoolBisimCounter.not_safe mode parent D p Q Sp

/-! ## Bisimilar trees with different pool observations -/

/-- In either mode the parent's extra step is invisible along all frames. -/
theorem parents_bisim (mode : Halt) : (machine mode).Bisim growing waiting :=
  Proofs.SSA.PoolBisimCounter.parents_bisim mode

/-- Both forks agree including their continuations at every result. -/
theorem spawn_bisim (mode : Halt) : (machine mode).Bisim (spawn growing) (spawn waiting) :=
  Proofs.SSA.PoolBisimCounter.spawn_bisim mode

theorem left_divAt (mode : Halt) (D : Finset ℤ) :
    Pool.DivAt (machine mode) sem (Pool.Env.still Unit emp) D
      (Pool.Cfg.closed 0 (spawn growing) emp) () () :=
  Proofs.SSA.PoolBisimCounter.left_divAt mode D

theorem right_not_divAt (mode : Halt) (D : Finset ℤ) :
    ¬ Pool.DivAt (machine mode) sem (Pool.Env.still Unit emp) D
      (Pool.Cfg.closed 0 (spawn waiting) emp) () () :=
  Proofs.SSA.PoolBisimCounter.right_not_divAt mode D

/-- Both closed scheduler outcomes are faults. A schedule that checks before
the parent runs suffices for `Machine.out` to discard every other outcome. -/
theorem masked_out (mode : Halt) :
    (machine mode).withSched.out (run (St.init (Tree.forget (spawn growing)))) 0 = none ∧
    (machine mode).withSched.out (run (St.init (Tree.forget (spawn waiting)))) 0 = none :=
  ⟨Proofs.SSA.PoolBisimCounter.masked_out mode growing (spawn_bisim mode).unfold.fs,
    Proofs.SSA.PoolBisimCounter.masked_out mode waiting (spawn_bisim mode).unfold.fs'⟩

/-- Even the observation-only order (`ShowsLeS` with empty stop postcondition)
fails from left to right, before imposing either pool's safety obligation. -/
theorem counterexample (mode : Halt) (s : Finset ℤ) :
    (machine mode).Bisim (spawn growing) (spawn waiting) ∧
      ¬ Pool.ShowsLe (machine mode) sem s (spawn growing) (spawn waiting) emp :=
  ⟨spawn_bisim mode, Proofs.SSA.PoolBisimCounter.not_showsLe mode s⟩

theorem not_equiv (mode : Halt) (s : Finset ℤ) :
    ¬ Pool.Equiv (machine mode) sem s (spawn growing) (spawn waiting) emp :=
  fun h => (counterexample mode s).2 h.1.shows

/-- No predicate on `R Unit` computes even this single divergence observation
on all finitely supported representatives. -/
theorem no_divAt_on_res (mode : Halt) :
    ¬ ∃ P : ((machine mode).res Unit (equivariant mode) (noInvent mode) w1).T Unit → Prop,
      ∀ c : FsTree ℤ (thrSigF ℤ Unit sig) Unit,
        P (((machine mode).toRes Unit (equivariant mode) (noInvent mode) w1).app c) ↔
          Pool.DivAt (machine mode) sem (Pool.Env.still Unit emp) {0}
            (Pool.Cfg.closed 0 c.1 emp) () () :=
  Proofs.SSA.PoolBisimCounter.no_divAt_on_res mode (equivariant mode) (noInvent mode) w1

end Silmaril.SSA.PoolBisimCounter
