# Heap critical sections in release/acquire memory

**[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)** wrote
*ssa-v2*, including the machines, resource protocols and hidden-pointer
example used here. The source revision is
`80df7eaef18731316a51ccf036a32b6eb662b033`. Section numbers refer to
`notes/lab-assertions-par.md`. The [port](../Krishnaswami/) preserves the
original statements. The elimination, precision, transport and composition
results here are new Silmaril proofs.

## Main result

Start with a **semantic triple for a whole heap critical section** in the
§8.7 local thread machine. The compiled section has a framed partial
correctness triple in the §9.4(d) RA thread machine. A continuation can
acquire another lock using the view key returned by the first section.
Two compiled threads can run in the original named lock scheduler.

1. [`section_iff`](Source/Thms.lean) characterizes the source triple.
   Write G for the heaps of a determinate unit-reply family. Taking G,
   executing c and exhaling G satisfies P and Q **iff** the ordinary
   heap tree c takes P ∗ G to Q ∗ G. The tree and Q have finite support.
   P can be arbitrary. Free, choice, loops and bottom are allowed here.
2. [`translate`](Source/Thms.lean) compiles this triple if no branch
   contains free. The input represents a heap in P at the thread's
   view key. The output is a pair (x, n) and a current representation
   at n of a private heap satisfying Q at x. Acquiring uses the lock
   view l and consumes the old thread view. Releasing forks l and
   returns the new key n. The protected part goes back to the lock.
3. [`translate_registered`](Source/Thms.lean) compiles a source section
   at any lock of the pinned registry. Alternatively use
   [`inside`](Compose/Thms.lean) directly with a separated heap-body
   contract, or `outside_thread` for ordinary private heap code.
   `sequence` checks the next precondition at the previous result and
   key. `iteration` routes both around each back edge and out of the
   loop. The continuation or loop family must have uniform finite
   support. `supports_locked` derives it for translated bodies.
4. [`parallel`](Compose/Thms.lean) gives a triple on the actual
   `raLockSched.inter`, restoring `LockInv` and both private posts.
   Supply an injective registry, a common finite bound on family
   supports, and a reply fixed by every permutation fixing the family.
   The last condition holds for unit replies. `Registered` confines
   transfers to that registry on every branch. It places no restriction
   on memory operands or the names hidden in the guarded heaps.

## Why the premises suffice

[Source](../../Proofs/SSA/RALockTranslation/Source.lean) uses unrestricted
`takeSet`. Any compatible invariant heap can enter without binding a
name. Coinduction strips the embedded body and pending exhale from the
source safety proof. At return, nonfaulting exhale supplies a real split
and a residual satisfying Q. In the other direction use the original
`Par/Take.triple_critical` pointwise on singleton private heaps.

[Ownership](Ownership/Thms.lean) proves that realizable `viewLock`
witnesses are finite and that two joined representations have disjoint
heap domains and distinct view keys. For `determinate`, candidate parts
for the same lock inside one store agree on overlaps, since they share
the view and the messages there. Both projected heaps therefore fit
inside a common heap. Source precision identifies them, then the
whole histories coincide. This works for varying heap domains, even
if the target family further restricts histories.

[Section](Section/Thms.lean) generalizes Krishnaswami's
`Model/RALock.raLock_triple_withLock`. It requires the body only on
**separated** inputs. The release rule needs a representable output
partition accepted by the family. The general `resource_thread` is
local and supports variable domains. The scheduled rule uses the
original fixed-domain `RA.HInv`. [Lift](Lift/Thms.lean) transports
whole memory trees by `Tree.mapSig`, preserving stepwise safety even
with a shared invariant and name-dependent posts.

The [pointer example](Pointers/Thms.lean) reads a guarded list twice.
Its second location is not fixed by the assertion. Each pointer can
escape after ownership returns to the lock. The two replies need not
be distinct. See [retained names](../RetainedNames/README.md) for the
fault in the client that assumes otherwise.

## Boundaries

- This is a compositional rule for bracketed sections with ordinary
  heap bodies. It gives no general translation of unbalanced transfers,
  nested lock acquisition, or the §8.8 knowledge component.
- The global state must split in the well-formed RA algebra. Disjoint
  keys alone do not make all views fit. A private view cannot share its
  key with a represented location. A held lock can block.
- [Raw triples](../RARawTriples/README.md) supply exact lowering,
  `free_not_exact`, the named parallel rule and
  `dynamicRelease_not_par`. Exact deletion of a history is impossible.
  Registry support alone is insufficient for arbitrary dynamic transfers.
- A local take can choose any compatible heap. Released values cannot
  be identified with the next input from the local triple alone.
  [Unlocked histories](../SeparationComparison/History/Thms.lean)
  allow stale reads. The [RA comparison](../../../docs/projects/compilers/ssa-v2/comparisons/ra.md)
  distinguishes this resource model from the pool and CAS-word models.
  No scheduler equivalence, fairness, termination or contextual
  equality follows from the triples.

## Public client

Build with `lake build --wfail +Silmaril.SSA.RALockTranslation.Thms`.
Save this as `Client.lean` and run `lake env lean -DwarningAsError=true Client.lean`.

```lean
import Silmaril.SSA.RALockTranslation.Thms

open SSA SSA.RALockTranslation Silmaril.SSA.RARawTriples

#print axioms section_iff
#print axioms translate_registered
#check sequence
#check iteration
#check parallel

example : (raLockM ℕ (Val ℕ) One).Triple (readTwice 0 1 2)
    (pre 1 {Heap.empty}) (result (pointerPost 2)) :=
  (pointer_twice 0 1 2).triple

example : ((resource 0 (LockNames.listFam (2 : ℕ))).sat ()).Nonempty := by
  obtain ⟨w, hw, _⟩ := pointer_realizable (0 : ℕ) 2 3 (by decide) (by decide) (by decide)
  exact ⟨w, hw⟩
```
