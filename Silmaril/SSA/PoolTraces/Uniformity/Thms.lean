module

public import Silmaril.SSA.PoolTraces.Uniformity.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolSide.Thms
import Silmaril.Proofs.SSA.PoolTraces.Uniformity.Hypotheses
import Silmaril.Proofs.SSA.PoolTraces.Uniformity.Links
import Silmaril.Proofs.SSA.PoolTraces.Uniformity.Square

/-!
# A counterexample to pool uniformity for a map that drops names

Neel Krishnaswami's *ssa-v2*, `lean/SSA/Thread/PoolUnif2.lean` at
`a71b579832bf8f7b353cd4e1b8583e1b9f59672a`, proves forward inclusion
under name retention. This new example on the pinned pool model satisfies
the other hypotheses, including equivalence of the rounds at every entry.
See the [guide](../../../../docs/ssa/guides/ssa-pool-uniformity.md).
-/

public section

namespace SSA.Pool.PoolTraces.Uniformity

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

/-! ## Machine and invariant -/

theorem w1 : NomSepAlg.W1 ℤ World := Proofs.w1

theorem persistent (a : sig.Act) : machine.PersAct a := Proofs.persistent a

theorem equivariant : machine.Equivariant := Proofs.equivariant

theorem noInvent : machine.NoInvent := Proofs.noInvent

theorem equivSem (π : FinPerm ℤ) (k : ℤ) (p : Share) (h : p ∈ sem k) :
    π • p ∈ sem (π • k) := Proofs.equivSem π k p h

theorem precise (k : ℤ) : Precise sem k := Proofs.precise k

/-- The example does not satisfy the stronger local enabling hypothesis. -/
theorem notLocal : ¬ machine.LocalAct ⟨some 1, .inl ()⟩ := Proofs.notLocal

theorem entriesSupported (X : Type) [Nominal ℤ X] (s : Set ℤ) : Supports s (entries X) :=
  Proofs.entriesSupported X s

theorem entriesMono (X : Type) [Nominal ℤ X] {D D' : Finset ℤ} (h : D ⊆ D') :
    Machine.namesPost (entries X) D ⊆ Machine.namesPost (entries X) D' :=
  fun _ he => ⟨he.1, he.2.trans h⟩

theorem linkedSupported : FunSupports (↑({0} : Finset ℤ) : Set ℤ) linked := Proofs.linkedSupp

theorem rankedSupported : FunSupports (↑({0} : Finset ℤ) : Set ℤ) ranked := Proofs.rankedSupp

theorem forgetSupported (s : Set ℤ) : FunSupports s forgetKey := fun _ _ _ => rfl

/-- Even enlarging the finite parameter set cannot give name retention on this invariant. -/
theorem dropsNames (s : Finset ℤ) :
    ∃ (x : ℕ × ℤ) (p : Share), (x, p) ∈ entries _ ∧
      ¬ supp x ⊆ s ∪ supp (forgetKey x) ∪ supp p :=
  Proofs.dropsNames s

variable {D : Finset ℤ} {p : Share} {x : ℕ × ℤ} {i : ℕ}

theorem forgetEntry (h : (x, p) ∈ Machine.namesPost (entries _) D) :
    (forgetKey x, p) ∈ Machine.namesPost (entries _) D := h

theorem initialEntry :
    (((0, 0) : ℕ × ℤ), emp) ∈ Machine.namesPost (entries _) {0} ∧
    Supports (↑({0} : Finset ℤ) : Set ℤ) (Tree.ret (0, 0) : Code (ℕ × ℤ)) :=
  ⟨⟨rfl, by simp [supp_emp]⟩, fun π hπ => (Tree.smul_ret π _).trans
    (congrArg Tree.ret (Prod.ext rfl (hπ 0 (Finset.mem_singleton_self 0))))⟩

/-! ## The premise holds for all four pool observations -/

variable {Q : Finset ℤ → Set (Unit × Share)}

theorem linkedSafe (h0 : 0 ∈ D) (hx : Supports (↑D : Set ℤ) (Tree.ret x : Code _))
    (hm : (x, p) ∈ Machine.namesPost (entries _) D) :
    machine.SafeD sem (fun U => sumPost (Q U) (Machine.namesPost (entries _) U))
      (fun _ => ∅) D (linked x) p :=
  Proofs.linkedSafe x h0 (Proofs.keyKnown hx) hm

theorem projectedSafe (h0 : 0 ∈ D) (hx : Supports (↑D : Set ℤ) (Tree.ret x : Code _))
    (hm : (x, p) ∈ Machine.namesPost (entries _) D) :
    machine.SafeD sem (fun U => sumPost (Q U) (Machine.namesPost (entries _) U))
      (fun _ => ∅) D (projected x) p :=
  Proofs.projectedSafe x h0 (Proofs.keyKnown hx) hm

theorem rankedSafe (h0 : 0 ∈ D) (hm : (i, p) ∈ Machine.namesPost (entries _) D) :
    machine.SafeD sem (fun U => sumPost (Q U) (Machine.namesPost (entries _) U))
      (fun _ => ∅) D (ranked i) p :=
  Proofs.rankedSafe i h0 hm

/-- On every invariant entry, projecting after the round is equivalent to projecting before it. -/
theorem square (h0 : 0 ∈ D) (hx : Supports (↑D : Set ℤ) (Tree.ret x : Code _))
    (hm : (x, p) ∈ Machine.namesPost (entries _) D) :
    Pool.Equiv machine sem D (projected x) (ranked (forgetKey x)) p :=
  Proofs.square x h0 (Proofs.keyKnown hx) hm

/-! ## The conclusion fails for divergence -/

theorem linkedLoopSafe (h0 : 0 ∈ D) (hx : Supports (↑D : Set ℤ) (Tree.ret x : Code _))
    (hm : (x, p) ∈ Machine.namesPost (entries _) D) :
    SafeRet machine sem D (Tree.dagger linked x) p :=
  Proofs.linkedLoopSafe x h0 (Proofs.keyKnown hx) hm

theorem rankedLoopSafe (h0 : 0 ∈ D) (hm : (i, p) ∈ Machine.namesPost (entries _) D) :
    SafeRet machine sem D (Tree.dagger ranked i) p :=
  Proofs.rankedLoopSafe i h0 hm

/-- The linked loop can keep forking in the empty, motionless environment. -/
theorem linkedDiv :
    DivAt machine sem (Env.still Unit emp)
      {0} (Cfg.one Tbl.nil 0 (Tree.dagger linked (0, 0)) emp none) .unit .unit :=
  Proofs.linkedDiv

/-- In the same environment the ranked loop cannot diverge, even after a finite prefix. -/
theorem rankedNoDiv :
    ¬ DivAt machine sem (Env.still Unit emp)
      {0} (Cfg.one Tbl.nil 0 (Tree.dagger ranked 0) emp none) .unit .unit :=
  Proofs.rankedNoDiv

/-- At the initial entry of `square`, forward inclusion fails and hence so does equivalence. -/
theorem notLe :
    ¬ Pool.Le machine sem {0} (Tree.dagger linked (0, 0)) (Tree.dagger ranked (forgetKey (0, 0))) emp :=
  Proofs.notLe

end SSA.Pool.PoolTraces.Uniformity
