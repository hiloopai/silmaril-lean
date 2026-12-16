# Can a parallel RA plan register a fresh lock?

**[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)** wrote
*ssa-v2*, including the lock machines, the nominal triples and the
proposal in §9.4(d). The reference revision is
`80df7eaef18731316a51ccf036a32b6eb662b033`. The results in this
directory are new Silmaril proofs about the unchanged [port](../Krishnaswami/).
Section numbers below refer to `notes/lab-assertions-par.md`.

**The original parallel postcondition cannot export a newly bound view
key as a free lock.** It cannot even export a newly bound *address*
in the fixed domain of such a lock. Pre-registering an entry for
each possible fresh key fails for a second reason. The postcondition
quantifies over all free sets, including sets the program never visits.
In the cases below it has no finite support and hence admits **no exit**.
The obstruction applies even to programs that destroy their new locks
before returning.

## What the text claims

| Pinned section | Scope |
| --- | --- |
| §§8.1–4, 8.7 | Finite lock context, precise closed assertions, acquire and release. §8.1 explicitly excludes creation, passing and hiding. Replacing inhale by unrestricted take removes the condition on the names *inside* each resource. The global triple still needs the renaming argument. |
| §8.8(a–d) and the pool proposition | The local machine remembers names. The transfer rules lift heap assertions over **any** initial and final K. The pool proof is an outline for triples for every initial K. [RetainedNames](../RetainedNames/README.md) supplies a supported, designated-transfer version. Forgetting K in agreement and equality beside peers are left open. |
| §9.4(c,d) | The action triples, the critical section with a fixed-domain guard and stepwise safety are proved. General heap-triple transport, named parallel triples, a nominal registry, a view-returning family, a memory-resident implementation and lock equality are listed as unfinished. There is no asserted translation of dynamic lock creation to this scheduler. |
| `notes/lab-assertions-threads.md` §§2–4, `notes/concurrent/model.md` | The later pool has actual `newlock[R]` and `destroy` nodes, a table indexed by names, formulas and fractional/held tokens. Creation splits off a precise resource and gives the full plain token. Destruction requires the full plain token and returns the resource. [RAModelBridge](../RAModelBridge/Thms.lean) interprets this pool with RA views. |

The proposed family indexed by a *reply* in §9.4(d) is distinct
from the registry indexed by *locks*. The former already fails
[functionality](../RALockTranslation/Limits/Thms.lean) for the naive
family of all exact view representations. Here each lock keeps its
original single designated reply.

## Why a fresh name cannot escape in the original invariant

[Support](Support/Thms.lean) works for any injective
[registry](../RALockTranslation/Compose/Defs.lean), including infinite
index types. The footprint is the view key and the invariant's heap
domain. Payloads, hidden pointers and old messages may contain still
more names. No bound on those additional names is assumed.

- `footprint_family` and `registration_bound` show that a common
  support bound on the registered families, as in
  [`plan_parallel`](../RALockTranslation/Flow/Thms.lean), already
  bounds every footprint with a realizable resource.
- `invariant_bound` proves the same necessary condition for any
  support of the whole shared invariant. `post_bound` needs only
  that the post entails the invariant. It covers posts restricting
  which locks can be free, including result-dependent restrictions.
- `exit_public` applies to every framed exit of every triple with
  such a post. For each free index, the footprint belongs to the
  support of the **restricted outcome**. In particular it misses
  the binder set of the original run. The theorem doesn't assume a
  plan, common support bound or particular code for registering a lock.

The [free flags](../Krishnaswami/Par/Lock/Defs.lean) carry the
**discrete** permutation action, even when the index type is made
from names. Suppose a footprint name lies outside a support of the
post. Swap it with a name fresh for that support and the store.
The flags still require exactly the same entry, while the store has
lost a required name. This contradicts membership in the post.
A triple may change representatives at exit. The free flags and the
support of the restricted outcome are invariant under that change.
For the single-entry precursor see
[`dynamicRelease_not_par`](../RARawTriples/README.md#named-locks).

## One family for each view name

For **any** invariant I with a finite witness heap k,
[`allKeys`](Template/Defs.lean) registers precisely the keys
outside the domain of k. This covers every legal view name because
all heaps of I have that domain. A key may occur as a stored value.
[`family_map`](Nominal/Thms.lean) proves the positive part of
the proposal. Permuting a family permutes its key whenever the
permutation fixes I's parameters. `family_injective` checks the
actual registry injectivity premise.

[`allKeys_not_equivariant`](Template/Thms.lean) permutes an
enabled acquire. It now dispatches to a different index while the
singleton set of free indices stays fixed. `allKeys_unbounded`
rules out a finite common bound and finite support of the invariant.

`pairPost_unsupported` uses the exact post of `plan_parallel`
with empty exit reservations. Each private post need only admit
one heap and reply. The two heaps with their view keys must be
separate and avoid the guarded domain. For any proposed support,
initialize those outputs beside one free lock at a key outside
the support. Applying `post_bound` gives a contradiction.
`pairPost_no_exit` thus rules out **every** exiting client with
this post, even at a different free set. `returns_not_parallel`
exercises the result on two return plans. Both source contracts
accept all heaps. Their posts and reservations need no names.

This refutes replacing the support premise in the unchanged rule
by support of the map of keys to families. It does not rule out a
state that permutes both the indices and their entries, a contract
that hides dead registrations, or translating a bounded protocol
using preassigned keys. The two-thread scheduler has no flag for
“absent” distinct from “held”. In the dynamic table these states
are distinct. Its [outcome comparison](../../../docs/projects/ssa-ra-model-bridge.md)
uses the standard pool and has its own treatment of free and ghost steps.

## Knowledge is a separate issue

The [whole-thread transport](../RALockTranslation/README.md#agreement-for-whole-threads)
allows supported reply/heap posts. The all-initial-K contract of
§8.8 gives the §8.7 premise for a bracketed heap body, and under
the stated allocation or coverage conditions for whole threads.
[Allocation before acquisition](../RALockTranslation/README.md#allocation-before-acquisition)
refutes the unrestricted implication even with an equivariant heap
post. This is a local reading comparison. It does not refute the
§8.8 pool proposition. The counterexample above needs neither
knowledge tests nor ghosts. Adding them to the permitted code
cannot restore the unrestricted parallel rule.

## Public client

Run `lake build --wfail +Silmaril.SSA.RALockRegistry.Thms`. Save the
following as `Client.lean` and run `lake env lean -DwarningAsError=true Client.lean`.

```lean
import Silmaril.SSA.RALockRegistry.Thms

open SSA Nom RA Machine RALockTranslation RALockRegistry Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]

example : FunSupports (↑(∅ : Finset A) : Set A)
    (fun l : A => viewLock (El := One) viewOnly l () ()) :=
  family_map viewOnly

example (I : HInv A (Val A)) (k : Heap A) (hk : k ∈ guard I) :
    ¬ (lockMachine (allKeys hk).locks).Equivariant :=
  allKeys_not_equivariant hk

example (I : HInv A (Val A)) (k : Heap A) (hk : k ∈ guard I) (τ : A) :
    Plan (allKeys hk) τ false ∅ (fun _ : Unit => ∅) (Tree.ret ()) (Tree.ret ()) :=
  .ret (fun _ : Unit => ∅) ()

example : (heapThreads A).Triple (Tree.ret ()) Set.univ Set.univ :=
  Triple.ret (sQ := ∅) (fun _ _ => Set.smul_set_univ) (fun _ _ => Set.mem_univ _)

#print axioms exit_public
#print axioms returns_not_parallel
```
