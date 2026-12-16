module

public import Silmaril.SSA.PowersetComparison.Reserve.Defs

import Silmaril.Proofs.SSA.PowersetComparison.Reserve

/-! New comparison with a restricted allocator for Neel Krishnaswami's
powerset calculus. The schema induction follows AssertionPowerset.HeapRules. -/

public section

namespace Silmaril.SSA.PowersetComparison

open _root_.SSA SSA.SepAlg AssertionPowerset HeapTheory Silmaril.Relational.UB

variable {X V Y : Type} [DecidableEq X] (B : Set X)

theorem wp_allocIn (v : V) (h : Heap X V) (Q : X × Heap X V → Prop) :
    Catastrophic.wp Q (allocIn B v h) ↔ ∀ i ∈ B, h.get i = none → Q (i, h.put i (some v)) :=
  Proofs.wp_allocIn B v h Q

omit [DecidableEq X] in
theorem vacant (hb : B.Infinite) (h : Heap X V) : ∃ i ∈ B, h.get i = none :=
  Proofs.vacant B hb h

theorem alloc_exact (v : V) : Exact {Heap.empty} (allocIn B v) :=
  Proofs.alloc_exact B v

variable (D : Data) [DecidableEq D.Loc] (B : Set D.Loc)
  {L : D.sig.LTy} {p q : D.spec.Point L}

/-- The four original contracts permit this implementation even with a finite supply. -/
theorem valid : (replace D.spec (reserve D B)).Valid :=
  Proofs.valid D B

/-- An infinite supply validates all six heap schemas and every permitted exchange. -/
theorem models (hb : B.Infinite) :
    (replace D.spec (reserve D B)).Models (transport (reserve D B) (Law D)) :=
  Proofs.models D B hb

/-- Necessary condition for derivability without the optional extensionality rule. -/
theorem every_supply (hb : B.Infinite) {U : Set D.State} {Q : Post D.State (D.spec.Exit L)}
    {fr : Bool} (h : D.spec.EqDer (Law D) false fr p q U Q) :
    Equal U (point (reserve D B) p).eval.1 (point (reserve D B) q).eval.1 Q :=
  Proofs.every_supply D B hb h

end Silmaril.SSA.PowersetComparison
