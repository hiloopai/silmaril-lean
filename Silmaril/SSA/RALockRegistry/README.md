# Can a parallel RA plan register a fresh lock?

**[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)** wrote
*ssa-v2*, including the lock machines, the nominal triples and the
proposal in §9.4(d). The reference revision is
`80df7eaef18731316a51ccf036a32b6eb662b033`. The results in this
directory are new Silmaril proofs about the unchanged [port](../Krishnaswami/).
Unqualified sections refer to `notes/lab-assertions-par.md`.
*Threads* means `notes/lab-assertions-threads.md`.

**The original parallel postcondition cannot export a newly bound view
key as a free lock.** It cannot even export a newly bound *address*
in the fixed domain of such a lock. Pre-registering an entry for
each possible fresh key fails for a second reason. The postcondition
quantifies over all free sets, including sets the program never visits.
In the cases below it has no finite support and hence admits **no exit**.
The obstruction applies even to programs that destroy their new locks
before returning. In the [dynamic standard pool](#dynamic-locks-in-the-standard-pool),
new registration and destruction do preserve the original contracts,
including posts monotone in growing knowledge.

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
are distinct. Its [outcome comparison](../../../docs/ssa/guides/ssa-ra-model-bridge.md)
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

## Dynamic locks in the standard pool

**The dynamic table can carry the permitted contracts.** Use
[`closed_exit` and `supported_correct`](Contracts/Thms.lean)
for the following distinct observations. These are new transfer
theorems for the original partial safety judgment on annotated
`Std` trees. They use the existing [RA table](../RAModelBridge/Defs.lean).
No balance or finite list of future lock keys is needed. A continuation
can compute the invariant from previous replies.

- *Threads* §3 allows a post Q(E) monotone in the names E known to
  the thread. `closed_exit` returns a completed
  [annotated pool run](../Krishnaswami/Thread/PoolClosed3/Defs.lean)
  with the **same** binder set B, reply x and live final heap as
  the given RA exit. The final knowledge is D ∪ B, with B disjoint
  from D. The main outbox contains (x, p) in Q(D ∪ B), where p
  includes the tokens. The registry agrees with the RA scheduler on
  free, held and absent locks. The original external frame is still
  a factor of the whole. No support bound on Q is needed here.
- *Threads* §4.2(b) asks for a **knowledge-independent, finitely
  supported** post T. `supported_correct` gives
  `RAModelBridge.Correct` with `Machine.plus T` if Q(E) implies
  T for every E. It suffices to take Q constant at T. This is a
  framed partial-correctness statement about restricted outcomes.
  The representative may change to avoid the frame and post.
  `plus` allows the heap of outstanding locks and children beside
  the main heap. It existentially hides the tokens.
- `closed_safe` certifies the initial configuration and excludes
  reachable faults even without either condition on Q. These
  results allow blocking and divergence.

Start with a well-formed RA memory m. Split its live heap as h · g.
The root view must be current on h. Choose a finite reservation D
containing the root and the **support** of the live heap including
stored pointers. Require `SafeD` of the annotated tree, knowing D,
from (h, emp), with post Q and empty stop post. This entails support
of the tree by D. A smaller local knowledge set can be enlarged by
`SafeD.weaken` for monotone posts. Extra names such as invariant
parameters may be reserved. Taking the minimum D gives exactly
`RAModelBridge.startAt`. All standard ghost actions meeting
`SafeD` are covered. A heap-changing logical action in this table
**resets** histories and views. This is a consequential difference
from a translation into the raw RA memory.

### Proof and visibility

1. [`pool_names`](Knowledge/Thms.lean) proves the exact D ∪ B
   equation for Krishnaswami's `RunG` when the initial pool and
   frame are supported by D, the machine invents no names and the
   algebra satisfies W1. A transfer only reveals names already
   present in the table. A fresh binding enters the knowledge set.
   `pool_posts` uses `GoodQ.step` and also tracks results left in
   the outbox while other threads continue.
2. [`literal_run`](Literal/Thms.lean) projects each certified RA
   step, then applies `Pool.Rel.forward`. The unannotated scheduler
   and the annotated pool agree at every projected endpoint.
   `literal_exit` flushes already ended threads without adding
   binders and recovers the post. Both results work from any
   specified related pool and supported frame, including a pool
   with live registrations. The exit theorem also needs the
   per-thread posts, monotonicity, `GoodQ` and valid initial outbox.
3. The initialization and name arguments adapt
   [RAModelBridge](../RAModelBridge/Thms.lean). Its
   `step_certified` supplies visibility and `certified_current`
   justifies projecting real accesses. Certification existentially
   witnesses visible parts. The separately projected `RunG`
   preserves the specified initial parts and their contracts.
   We do not identify the two witnesses. The earlier `out_eq`
   compares restricted heap outcomes in both directions. The
   literal projection here is from the RA table to the annotated
   standard pool only.

### Fresh invariant parameters

[`create R destroy`](Creation/Defs.lean) registers an arbitrary
standard invariant R and returns the fresh name ℓ. With
`destroy = true`, it destroys the lock before returning. In the
[local contract](Creation/Thms.lean), the name is outside D and
known at exit. The main part is the full plain token for the live
lock, or satisfies R after destruction. `create_exit` realizes
each ℓ outside D when D supports R and the initial owned part
satisfies R. Creation publishes the thread view. Destruction
collects the lock view and removes the registration. Neither
changes the histories. The name remains reserved.

The lock ID and view key can differ. The following
[program](Address/Defs.lean) avoids relying on their identification.

1. Allocate a cell x with payload v.
2. Register a fresh lock ℓ whose invariant is `ptAny x` at level n.
3. Return x with the lock **free**.

[`allocateGuard_safe`](Address/Thms.lean) proves the monotone
post `guarded n D` from the empty part whenever D supports v.
The post names x in the formula in the full token. Both x and ℓ
are fresh and known. `guardToken_support` forgets final knowledge
but retains that token and freshness for D. The resulting predicate
is supported by D, so `allocateGuard_correct` also supplies the
§4.2(b) contract. `allocateGuard_exit` gives an actual RA exit
for **every** x outside D at clock zero and every ℓ outside
D ∪ {x}. In an initial memory all clocks are zero.

By `cell_footprint` the original `RA.cellInv y` forces y into
the footprint regardless of the view key. By `private_reply_ne`
an exit restoring a free entry with this invariant and returning y
cannot match the source's private reply ν{x, ℓ}.x, **even after
renaming**. This rules out a translation preserving the registration,
the address it guards and the restricted reply together. It does
not apply to a target that hides the registration or changes how
indices are permuted. Partial correctness by itself never requires
a target exit.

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

open SSA.RAModelBridge

example (R : Std.Fml A) (D : Finset A) (hR : supp R ⊆ D)
    (p : Part A (Heap A) (Std.Fml A)) (hp : p ∈ (Std.thr A).sem R) :
    (Std.model A).Mt.SafeD (Std.thr A).sem (created R true D)
      (fun _ => ∅) D (create R true) p :=
  create_safe true hR hp

example (root : A) (w : Heap A) (v : Val A) (n : ℕ) (D : Finset A)
    (hd : insert root (supp w) ⊆ D) (hv : supp v ⊆ D)
    (x ℓ : A) (hx : x ∉ D) (hl : ℓ ∉ insert x D) :
    ∃ d, RAModelBridge.Exits root (startKnown (allocateGuard v n) (Memory.initial w) D) {x, ℓ} x d ∧
      d.pool.lk.val ℓ = some .free := by
  obtain ⟨d, he, hf, _⟩ := allocateGuard_exit n (initial_wf w) hd hv hx rfl hl
  exact ⟨d, he, hf⟩

example (root : A) (w : Heap A) (v : Val A) (n : ℕ) (D : Finset A)
    (hd : insert root (supp w) ⊆ D) (hv : supp v ⊆ D)
    {B : Finset A} {x : A} {d : Config A A}
    (he : RAModelBridge.Exits root (startKnown (allocateGuard v n) (Memory.initial w) D) B x d) :
    x ∉ D ∧ x ∈ d.known := by
  obtain ⟨_, _, _, _, _, _, _, _, hp⟩ :=
    closed_exit (initial_wf w) (SepAlg.join_comm (SepAlg.join_emp w)) initial_visible
      hd (allocateGuard_safe n hv) (guarded_mono n D) he
  exact ⟨hp.1, hp.2.1⟩

example {L : Type} [DecidableEq L] (g : Registry A L One) (i : L)
    (c : Tree (raLockSig A (Val A) One).R A)
    (P : Set (WStore A (Val A) × Free L)) (Q : Set (A × WStore A (Val A)))
    (tr : (lockMachine g.locks).Triple c P (SepAlg.starPost (upPost L Q) (LockInv g.locks)))
    {p f w : WStore A (Val A) × Free L} (hp : p ∈ P) (hj : SepAlg.Join p f w)
    {C : Finset A} {y : A} {u : WStore A (Val A)} {F : Finset L}
    (he : (lockMachine g.locks).Exits c w C y (u, Free.some F)) (hi : i ∈ F)
    (hcell : g.inv i = cellInv y) (x ℓ : A) :
    Res.mk C y ≠ Res.mk {x, ℓ} x :=
  private_reply_ne (fun _ h => shared_post h) tr hp hj he hi
    (by rw [hcell, cell_footprint]; simp) (Finset.mem_insert_self _ _)

#print axioms closed_exit
#print axioms supported_correct
#print axioms allocateGuard_exit
#print axioms private_reply_ne
```
