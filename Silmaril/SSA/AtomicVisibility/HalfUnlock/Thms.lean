module

public import Silmaril.SSA.AtomicVisibility.HalfUnlock.Defs
import Silmaril.Proofs.SSA.AtomicVisibility.HalfUnlock

/-! Specialize Neel Krishnaswami's CAS and fork rules from *ssa-v2*.
The client and schedule are new. -/

public section

namespace SSA.AtomicVisibility.HalfUnlock

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {s : Finset A} {l c : A}

/-- The typed pool may start with either value of the private bit. -/
theorem triple (hc : c ∈ s) :
    Protocols.ATriple isem iapp s (bitAt (IFam A) (IFml A) c) (program c) (post c) :=
  Proofs.triple hc

/-- In particular the initial good world with the zero bit exists. -/
theorem fits (c : A) : Fits isem iapp (Atomic.retPost (post c)) (fun _ => ∅) emp (start c) :=
  Proofs.fits c

/-- Every successful exit gives the main thread the guard as a subpart.
Its entire atomic holding measures exactly one half. Unlock is forced. -/
theorem owner {B : Finset A} {w : World A (IFam A) (IFml A) (Reply A)}
    (run : Machine.Chain (Accounting.Linked isem iapp (Atomic.retPost (post c)) (fun _ => ∅) emp)
      (start c) B w) (done : w.cfg.1.Done (l, .inr .unit)) :
    (∃ p, Sub p (w.data.pt Thr.main) ∧
      p ∈ vstar (atTok (IFml A) (1/2) l (.lock c)) (bitAt (IFam A) (IFml A) c) (w.cfg.2.view Thr.main)) ∧
      ((w.data.pt Thr.main).1.2.val l).map ACell.q = some (1/2) ∧
      CASWinners.MustWrite l (.num 1) (.num 0) (w.cfg.2.view Thr.main) w.mem :=
  Proofs.owner run done

/-- A reachable proper fractional owner. The parent and stopped child
have different possible unlock replies in the same memory. These are
machine outcomes at the two views. The program ends at acquisition. -/
theorem schedule (c : A) :
    ∃ (l a : A) (B : Finset A) (w : World A (IFam A) (IFml A) (Reply A)),
      Machine.Chain (Accounting.Linked isem iapp (Atomic.retPost (post c)) (fun _ => ∅) emp)
        (start c) B w ∧ w.cfg.1.Done (l, .inr .unit) ∧ Sum.inl a ∈ w.cfg.1.threads ∧
      ((w.data.pt Thr.main).1.2.val l).map ACell.q = some (1/2) ∧
      CASWinners.MustWrite l (.num 1) (.num 0) (w.cfg.2.view Thr.main) w.mem ∧
      CASOutcomes.Step l (.num 1) (.num 0) (w.cfg.2.view (.inl a)) w.mem
        (.inl (.num 0)) (w.cfg.2.view (.inl a)) w.mem :=
  Proofs.schedule c

end SSA.AtomicVisibility.HalfUnlock
