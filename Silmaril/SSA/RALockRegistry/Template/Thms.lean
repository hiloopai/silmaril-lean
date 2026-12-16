module

public import Silmaril.SSA.RALockRegistry.Template.Defs
import Silmaril.Proofs.SSA.RALockRegistry.Template

/-! The proposal to index view locks by all possible names, with
Neel Krishnaswami's original free-index action and nominal triples.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockRegistry

open Nom RA Machine SepAlg RALockTranslation Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {I : HInv A (Val A)} {k : Heap A} {D : Finset A}

/-- Neither the shared invariant nor all individual entries have
a common finite support, despite family_map. -/
theorem allKeys_unbounded (hk : k ∈ guard I) (D : Finset A) :
    ¬ Supports (↑D : Set A) (LockInv (allKeys hk).locks) ∧
      ¬ (∀ i, supp ((allKeys hk).family i) ⊆ D) :=
  Proofs.allKeys_unbounded hk D

/-- A single separated pair of admissible private outputs suffices.
The conclusion concerns the entire post, even if the actual run
restores an empty set of free locks. -/
theorem pairPost_unsupported (hk : k ∈ guard I) {τ ρ : A}
    {Q : Set (X × Heap A)} {T : Set (Y × Heap A)} {x : X} {y : Y} {p q : Heap A}
    (hp : (x, p) ∈ Q) (hq : (y, q) ∈ T) (ht : p.val τ = none) (hr : q.val ρ = none)
    (hpri : Disjoint (insert τ p.dom) (insert ρ q.dom))
    (hshared : Disjoint ({τ, ρ} ∪ (p.union q).dom) k.dom) (D : Finset A) :
    ¬ Supports (↑D : Set A) (pairPost hk τ ρ Q T) :=
  Proofs.pairPost_unsupported hk hp hq ht hr hpri hshared D

/-- No program with an exit from its framed precondition can satisfy
this parallel post. This applies regardless of the implementation of
registration and destruction in the program. -/
theorem pairPost_no_exit (hk : k ∈ guard I) {τ ρ : A}
    {Q : Set (X × Heap A)} {T : Set (Y × Heap A)} {x : X} {y : Y} {t q : Heap A}
    (ht : (x, t) ∈ Q) (hq : (y, q) ∈ T) (hτ : t.val τ = none) (hρ : q.val ρ = none)
    (hpri : Disjoint (insert τ t.dom) (insert ρ q.dom))
    (hshared : Disjoint ({τ, ρ} ∪ (t.union q).dom) k.dom)
    {c : Tree (raLockSig A (Val A) One).R (X × Y)} {P : Set (WStore A (Val A) × Free (Keys k))}
    (tr : (lockMachine (allKeys hk).locks).Triple c P (pairPost hk τ ρ Q T))
    {p f w v : WStore A (Val A) × Free (Keys k)} (hp : p ∈ P) (hj : Join p f w)
    {B : Finset A} {z : X × Y} : ¬ (lockMachine (allKeys hk).locks).Exits c w B z v :=
  Proofs.pairPost_no_exit hk ht hq hτ hρ hpri hshared tr hp hj

/-- Even two return plans with the true source post refute replacing
the common bound by nominal indexing in the unchanged scheduler. -/
theorem returns_not_parallel (hk : k ∈ guard I) {τ ρ : A}
    (hτ : τ ∉ k.dom) (hρ : ρ ∉ k.dom) (hne : τ ≠ ρ) :
    let g := allKeys hk
    ¬ (lockMachine g.locks).Triple (g.sched.inter (Tree.ret ()) (Tree.ret ()))
      (star (up (Keys k) (star (carry g τ false Set.univ ∅) (carry g ρ false Set.univ ∅))) (LockInv g.locks))
      (pairPost hk τ ρ Set.univ Set.univ) :=
  Proofs.returns_not_parallel hk hτ hρ hne

/-- Renaming an enabled take at a free lock changes its dispatch
index but leaves the free flags alone. -/
theorem allKeys_not_equivariant (hk : k ∈ guard I) :
    ¬ (lockMachine (allKeys hk).locks).Equivariant :=
  Proofs.allKeys_not_equivariant hk

end SSA.RALockRegistry
