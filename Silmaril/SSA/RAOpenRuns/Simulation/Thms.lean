module

public import Silmaril.SSA.RAOpenRuns.Simulation.Defs
import Silmaril.Proofs.SSA.RAOpenRuns.Simulation

/-! Two directions at the same SC state for Neel Krishnaswami’s non-atomic machines. -/

public section

namespace SSA.RAOpenRuns

open Nom SepAlg Pool RAV
open scoped ProdAlg

variable {A W Mem F X : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  [Nominal A F] [Nominal A X] {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {sem : F → Set (Part A W F)}
variable {R : Over M Mem} {E : Pool.Env A W F X} {C : Plan S E} {u v : State S E Mem}
  {x y : Base S E} {b : Bool}

omit [Nominal A X] in
/-- Every RA turn projects to an SC turn, with no safety hypothesis. -/
theorem erase_turn (ht : Turn R sem E u v) : (sys M sem E).step u.1 v.1 :=
  Proofs.erase_turn ht

omit [Nominal A X] in
/-- Projection preserves the observer's control state and mark. -/
theorem erase_visit (hv : Visit R sem E C u b v) : (sys M sem E).move u.1 b v.1 :=
  Proofs.erase_visit hv
variable [MulAction (FinPerm A) E.Q] {D B : Finset A} {σ : Cfg A S W F X}
  {q : E.Q} {h : History A Mem} {t : A} {k : S.Kind} {a : S.Arg k}
  {κ : S.Ret k → Tree (thrSigF A F S).R X} {p : Part A W F}

/-- Currency on the local part suffices even beside a nonempty frame. -/
theorem safe_action (hr : Ready R sem E ((D, σ, q), h))
    (hp : σ.pool.val t = some (Tree.node ⟨.inl k, a⟩ κ, p)) :
    R.MR.step ⟨k, (a, h.view (.thr t))⟩ h.mem ≠ none :=
  Proofs.safe_action hr hp

/-- Every RA turn preserves the invariant. -/
theorem ready_turn (hr : Ready R sem E u) (ht : Turn R sem E u v) : Ready R sem E v :=
  Proofs.ready_turn hr ht

/-- Every SC turn lifts with the very same names and continuation. -/
theorem lift_turn (hr : Ready R sem E (x, h)) (s : (sys M sem E).step x y) :
    ∃ h', Turn R sem E (x, h) (y, h') :=
  Proofs.lift_turn hr s

/-- Every compatible observer move preserves the invariant. -/
theorem ready_visit (hc : Compatible M E C) (hr : Ready R sem E u)
    (hv : Visit R sem E C u b v) : Ready R sem E v :=
  Proofs.ready_visit hc hr hv

/-- Every offered move lifts, preserving the mark exactly. -/
theorem lift_visit (hc : Compatible M E C) (hr : Ready R sem E (x, h))
    (s : (sys M sem E).move x b y) : ∃ h', Visit R sem E C (x, h) b (y, h') :=
  Proofs.lift_visit hc hr s

omit [Nominal A X] [MulAction (FinPerm A) E.Q] in
/-- Projection is a simulation without any hypothesis on initial views. -/
theorem project (R : Over M Mem) (C : Plan S E) :
    Sys.Sim (system R sem E C) (sys M sem E) (fun u x => u.1 = x) :=
  Proofs.project R C

/-- The inverse simulation threads the invariant through each successor. -/
theorem replay (R : Over M Mem) (hc : Compatible M E C) :
    Sys.Sim (sys M sem E) (system R sem E C) (fun x u => x = u.1 ∧ Ready R sem E u) :=
  Proofs.replay R hc

/-- Arbitrary finite interleavings preserve all owners' currency. -/
theorem ready_reach (hc : Compatible M E C) (hr : Ready R sem E u)
    (run : (system R sem E C).Reach u v) : Ready R sem E v :=
  Proofs.ready_reach hc hr run

/-- Joint deadlock is preserved and reflected, including observer enabledness. -/
theorem dead_iff (hc : Compatible M E C) (hr : Ready R sem E u) :
    (system R sem E C).Dead u ↔ (sys M sem E).Dead u.1 :=
  Proofs.dead_iff hc hr

/-- No reachable pool has a failed annotated check or a native fault. -/
theorem no_fault (hc : Compatible M E C) (hr : Ready R sem E u)
    (run : (system R sem E C).Reach u v) : ¬ FaultAt R sem E v :=
  Proofs.no_fault hc hr run

end SSA.RAOpenRuns
