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
§8.7 local thread machine or its [§8.8 reading](#taking-a-lock-with-retained-names).
The compiled section has a framed partial
correctness triple in the §9.4(d) RA thread machine. A continuation can
acquire another lock using the view key returned by the first section.
Two compiled threads can run in the original named lock scheduler.
The exact variant excludes free. The [retiring variant](#composing-sections-that-free-locations)
handles free across successive sections. The [nested variant](#nested-locks-and-the-callers-view-key)
works under a finite list of registered locks.
[Independent acquire and release](#independent-acquire-and-release)
allows a caller to enter or leave with designated locks held. For a
whole program, [`plan_thread` and `plan_parallel`](#branches-and-loops-across-transfers)
transfer semantic triples through result-dependent branches and loops.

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
name. Coinduction strips the pending exhale and the heap embedding from the
source safety proof. At return, nonfaulting exhale supplies a real split
and a residual satisfying Q. The converse applies the original take rule on singleton private
heaps and the exhale rule on each reply slice of Q.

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

## Taking a lock with retained names

In [§8.8](../Krishnaswami/Par/Known/Thms.lean), the thread remembers a
finite set K of names. A take binds the acquired names outside K and
the family's support. A give remembers the names of the released
part. The following results use the actual `withKnown` operations
with unit replies. They concern a single bracketed section with an
ordinary heap body and a post Q that observes just the reply and
private heap. Use the same determinacy and support hypotheses as
for `section_iff`.

- [`tracked_at_iff`](Known/Thms.lean) characterizes the triple from
  a private heap p and **any fixed K**. Put D equal to the union of
  the support of p and finite supports for the tree and Q. The body
  receives p separated from a heap k satisfying the guard G. Every
  name of k in D must belong to K or the support of the lock family.
  At exit the body must restore the original G beside Q. The
  [incoming restriction](Tracked/Defs.lean) applies only at entry.
- [`tracked_cover`](Tracked/Thms.lean) lets K depend on each compatible
  pair of heaps. If they are all covered, one recovers the full body
  rule. In particular, `tracked_one_iff` shows that checking
  **K = D ∖ supp F** at each p is equivalent to checking all initial K.
  The possible heaps in the guard need no common support bound.
- `tracked_iff` and `readings_iff` identify this all-K triple with
  the ordinary separated body triple and the §8.7 triple, respectively.
  Apply `untrack_section` before `translate`, `translate_registered`,
  `translate_retired` or `registered_retired`. Only the contract
  crosses this translation. The RA machine has no K component.

[Elimination](../../Proofs/SSA/RALockTranslation/Tracked.lean) uses
the [retained-name take step](../RetainedNames/Reading.lean) and
replays framed heap steps on the owned heap. A growing finite avoidance
set protects all names learned at take. In the
[converse](../../Proofs/SSA/RALockTranslation/Known.lean), freshening
as in Krishnaswami's `takeKSet_rep` yields an incoming heap for each
outcome. `tracked_body` lifts the whole tree by projecting the bound
representatives of ordinary actions. The original give rule restores
the private post.

[`pointer_known`](Alias/Thms.lean) gives a sharp example. The lock
guards the two cells x ↦ a and a ↦ 0 with a ≠ x. Read x and give
back both cells. For b ≠ x, the triple saying the reply differs
from b holds **iff b ∉ K**. In that case an alias at b is bound and
can be renamed away from the post. This is a property of nominal
triples, which admit fresh representatives. It does not assert
inequality for every raw choice of spelling. With b known, the
guard can lend b as a free name. Thus `empty_known_insufficient`
refutes transfer to §8.7 from K empty alone.

### Agreement for whole threads

[`plain`](Aware/Defs.lean) changes the signature of a §8.8 tree.
It maps takes to §8.7 takes, gives to exhales and ordinary
actions to the same heap actions. It preserves all replies.
`plain_section` identifies the two section trees under this map.

Suppose the original tree and the final reply/heap post Q have
finite supports s and t. P can be arbitrary. The §8.8 pre
`kn P` admits **all initial finite known sets K**. The post
`knPost Q` forgets the final K.

- [`plain_implies_tracked`](Forget/Thms.lean) transfers the §8.7
  triple to §8.8 whenever the mapped actions satisfy the pinned
  `TAct` discipline. In particular, ordinary allocation and
  guards with unbounded hidden names can both occur.
- `covered_iff` gives **both directions** when gives are
  determinate and `Acts (coveredAct alloc D) c` holds. Choose
  one row for the entire tree. `covered_section`, `Acts.bind`
  and `Acts.dagger` construct action proofs.
- [`covered_elim`](Aware/Thms.lean) needs just one successful
  choice of K per initial heap p in P. The last column states
  the requirement for this weaker premise.

| Mode | Ordinary actions | Heaps k on every take of F | Sufficient K |
| --- | --- | --- | --- |
| `false`, D empty | All except allocation | Arbitrary | Contains s ∪ t ∪ supp p |
| `true`, finite D | All | supp k ⊆ D ∪ supp F | Contains D |

Heap support includes names stored **as values**. A bound on
locations alone need not satisfy the second row. These are
sufficient conditions. For a single bracketed heap body,
`readings_iff` allows both allocation and unbounded hidden names.

In the [proof of elimination](../../Proofs/SSA/RALockTranslation/Aware.lean)
each framed §8.7 step moves to the private heap. Its reply and
resulting heap must be reproducible in §8.8. In the first row,
knowledge keeps up with the names used by the thread, and fresh
take binders enter K. In the second row, D already covers hidden
names. Allocation binders are chosen fresh for K and remain
outside K. In the [other direction](../../Proofs/SSA/RALockTranslation/Forget.lean)
a take projects to a take with no binder. An ordinary action
projects with its original binder. Both proofs use stepwise safety
and allow loops and transfers without a matching give or take.

`covered_plan` transfers the all-K triple to an RA thread when
`plain c` has a [plan](#branches-and-loops-across-transfers) and
the exit reservation predicate has uniform finite support.
For two clients apply `covered_all` to each and use `plan_parallel`.
The balance requirements of the RA plan still apply.

### Allocation before acquisition

Can the all-K premise replace the §8.7 premise for *every* balanced
RA plan? **No, even for a single lock with a fixed one-cell domain.**
This is a new counterexample to extending `readings_iff` past its
section boundary. It uses Krishnaswami's original `RA.cellInv x`.

The [program](Collision/Defs.lean) allocates a private cell b with
value 1, takes the lock, reads x and releases the lock. The post
`privateFresh` says the final private heap has just that cell and
the returned value differs from the pointer b. The code is supported
by {x}, and the post by the empty set. `allocation_plan` checks
the two blocks, with no lock held between them or on exit.

| Machine | What the client can conclude |
| --- | --- |
| [§8.8 heap](Collision/Thms.lean) | `allocation_known` proves the post from the empty heap for every initial K. Allocation avoids K and **leaves K unchanged**. If x stores b, the take would have to bind b, which already belongs to the private heap's support. |
| [§8.7 heap](Collision/Thms.lean) | `allocation_plain` refutes the post. A fitting loan can be x ↦ b. `cell_hidden` shows why no finite D covers the hidden names of this invariant. |
| [Local RA](PrivateAlias/Thms.lean) | For distinct τ, l and x, `allocation_alias_exit` constructs an exit returning b from the private zero view at τ. The allocated b and both temporary view keys are distinct and can avoid any finite set. `allocation_ra` refutes the translated triple both with and without retirement. |
| [Named RA](GlobalAlias/Thms.lean) | If x already has a history when the **same tree** starts, `named_allocation_read` proves that every uninterrupted exit returns a message payload from that history. Its names avoid **all** the binders. Visibility at the lock view forces the latest value. |

The local witness selects the loan **after** allocating. Its payload
may refer to the new key because the history domains are disjoint.
Renaming the private cell and reply together preserves their equality.
The named machine allocates in the whole store. Every old message,
including its published view, contributes names to that store's
support. More generally, `binders_avoid_message` protects those
names through any completed registered run, including interleavings.
A peer could add a message, so the conclusion about which payload
is read needs the separate execution premise.

For other clients, [`borrow_local`, `return_local` and
`reserved_read_exit`](ReservedRead/Thms.lean) work with any registered
guard, its designated reply and any **given** compatible owners.
The read can address either heap. The chosen return restores the
private heap at τ and the two temporary binders can avoid any
finite set. In the named machine, `allocation_borrow_read` gives
the exact set of possible read replies after an allocation and
successful adjacent borrow, for a cell initially visible at the
lock key. It needs no currency at other cells. See the
[exact named outcomes](#exact-outcomes-of-a-named-critical-read)
for the converse and the stale-view case.

## Recovering heap triples for guarded reads

[Read](Read/Thms.lean) proves a converse for the critical section
whose body reads x. The RA post `result Q` observes the reply and
the current private heap. Q has finite support.

| Rule | What must hold |
| --- | --- |
| `compatible_iff` | Some well-formed pair of exact owners exists iff the two view keys and the two history domains are pairwise disjoint. Zero views witness existence. Stored pointers may cross between parts. |
| `guarded_read_iff` | At fixed keys τ and l, for **every** such private heap h in P and lock heap k in the determinate unit family F, x must exist in their union and its value v must satisfy Q with h. |
| `guarded_read_all` | The RA triple at **all** pairs of keys is equivalent to the whole §8.7 triple, hence also to the all-K §8.8 triple. Fresh keys exist for each pair of heaps. |
| `pointer_ra` | For the two-cell list with head x, let l and τ be distinct and different from x. For b ≠ x, excluding b is valid in RA iff b = τ or b = l. The list would need a history at b, where the view already sits. |

The positive rule [`withLock_fits`](Section/Thms.lean) checks the
body for each compatible input. For necessity,
[`guarded_read_exit`](Execution/Thms.lean) constructs a local
five-step execution from **any given** compatible exact owners.
It selects that guard, reads the specified value, returns the guard
and retains the unchanged private heap at a key fresh for any
prescribed finite set. This avoids the post's support when testing
a nominal triple. If x is absent, `guarded_read_fault` reaches a
fault after join. Both results concern the local take machine.

Compare `pointer_known` with `pointer_ra`. With b outside both
view keys and K, the fixed-K triple excluding b holds and the RA
triple fails. With b a view key, the RA triple holds while the
all-K triple fails. Thus a fixed pair of keys can also be too
restrictive for recovering a heap triple. This converse concerns
a single read and says nothing about equality of final stores.

## Composing sections that free locations

The [retiring variant](Retired/Thms.lean) accepts **every heap action**.
It uses the same tree translation. A free becomes a write of zero.
`retired_split` and `retired_post` show that the existing
`RARawTriples.Represents true` amounts exactly to extending the live
heap by a disjoint finite heap of zeros. A single view is current for
both. The live/retired partition is existential. A live zero is
indistinguishable from a retired zero by value alone.

Use `translate_retired` locally, `registered_retired` for a named
lock, and `outside_retired` for a private block. Replace P by
`star P (zeros A)` and Q by `starPost Q (zeros A)`. The initial
extension may be empty. Frame the incoming zeros around the **source**
body. Apply the existing all-operations heap triple, fold together
the old and new zero heaps by `retired_idempotent`, and assign those
locations to the **private** owner at release. The guarded heap still
satisfies the exact invariant. This post fits the next retiring
precondition. `retire_sum` distributes the extension over loop exits
and back edges. `supports_retired` keeps the original support bound.

[`parallel_reacquire`](Reacquire/Thms.lean) schedules two clients that
each free a private cell under the lock, release, reacquire and read a
guarded cell. Both return its specified value on exit. The fixed
current heap of the lock is restored. `parallel_initial` constructs
the starting split with one free lock from separated heaps, distinct
available view keys and zero initial views. Pointers stored in a
part can refer to names in other parts. Old messages and retired keys
remain in the RA store, so allocation can exclude reuse allowed by
the source heap. These are partial triples and entail no equation
equating free with deletion of a history.

## Nested locks and the caller's view key

In §9.4(d), a section consumes its caller's view on entry and returns
a fresh key on release. In a nested call the consumed key would
belong to the enclosing lock. That lock must get its designated
view back on release. Silmaril's [`keepKey`](Key/Defs.lean) adds
one fork and one join using the existing machine and families.

1. Fork the caller's key τ. Assign the owned histories to the
   copy. Keep the old view at τ with an empty history domain.
2. Frame that view around the callee, starting with the copy's key.
   The callee may change its key repeatedly.
3. Join the returned key into τ. The merged view is current for the
   returned histories. The callee's reply is passed on.

[`keepKey_thread`](Key/Thms.lean) takes a uniformly supported family
of callees satisfying the key-changing contract, a supported heap
post and permission for the two extra actions. `nested_thread`
specializes this to a section with a precise resource and an RA
body. `nested_registered` retains the registry action discipline.
This solves the key-retention problem by an extra framed view. It
keeps the **key**, and the timestamps at that key can advance.
The proposed indexed family in §11.4 still fails the uniqueness
test [below](#histories-and-the-limits-of-heap-assertions).

For any finite list of registered locks, take them in list order,
execute the ordinary heap tree, then exhale in reverse order.

| Interface | Contract |
| --- | --- |
| [`bracket_iff`](Source/Thms.lean) | One §8.7 bracket around **any** supported admissible thread. Its triple is equivalent to the thread triple with the guard separated on both sides. |
| [`stack_iff`](Stack/Thms.lean) | Eliminate the entire source stack, including an empty list. The heap body receives and restores one separated guard per entry. |
| `stack_exact`, `stack_retired` | Compile the whole source triple, saving and restoring every enclosing key including the outermost one. |
| `enter_exact`, `enter_retired` | Use the pinned key-changing section at the outermost lock. Save and restore each inner caller's key. The result fits `sequence`, `iteration` and `parallel`. |

The source body and post must have finite support. The exact
variants exclude free on every branch. With free, retired keys
remain private and every guard is restored exactly. The registry
uses the original fixed-domain invariants. No lock-order or
distinctness hypothesis is necessary for these **partial** triples.
A repeated lock can block. The [two-lock example](../SpawnLaws/LockOrder/Thms.lean)
of §10.12 illustrates blocking in the free-bit machine. Neither the
extra operations nor this proof equate scheduling or outcomes.

## Independent acquire and release

What if the caller releases the **first** of two held locks first?
A different Silmaril protocol in [Transfer](Transfer/Defs.lean)
uses the original operations and families. The thread executes
ordinary actions at its private key τ throughout. Each held lock
has a separate [reservation](Hold/Defs.lean) consisting of the
designated view at l, with no histories assigned to it. The timestamps
in that view need not be zero.

| Operation | Steps and partition |
| --- | --- |
| `borrow` | Take the registered resource at l. Fork l and join the copy into τ. The protected histories now belong to the thread at τ. Keep the view at l. |
| `returnLock` | Fork τ and join the copy into l. Give the restored guard at l. The remaining histories stay current at τ. |

Here [`transfer_triple`](Transfer/Thms.lean) transfers an arbitrary
subheap from one current owner to another while retaining both keys.
Choosing the histories to transfer is part of the separation proof.
The tree only copies and joins views. The transfer carries the
timestamps of the **whole** published view.

[`takeOnly_iff`, `giveOnly_iff`](Separate/Thms.lean) characterize
the original §8.7 heap operations by separated inclusions.
`borrow_of` and `returnLock_of` transport the individual source
triples for registered families. Use an unheld lock on take and
a held lock on give. [`reserve_frame`](Hold/Thms.lean) carries
any finite set of outstanding reservations through private code.
A reservation is owned memory. The global lock bit does not perform
a caller identity check.

[Blocks](Block/Thms.lean) can start and end with different held sets.
Take the list `is` in order, run the ordinary heap tree and release
the **reverse** of the independent list `js`.

- `block_iff` characterizes the entire source triple by
  the heap body triple on `lent g is P` and `restored g js Q`.
  It uses [`takeBefore_iff` and `release_iff`](Source/Thms.lean)
  independently. There is no heap-side balance requirement.
- `block_exact` and `block_retired` compile the whole source
  triple. Require supported code, P and Q. Each list is duplicate
  free. For incoming reservations K and outgoing reservations H,
  require **K ⊎ set(is) = H ⊎ set(js)**, with both unions disjoint.
  Locks can stay held, arrive already held, or be released in any
  order. Only the exact variant excludes free.
- `block_thread` surrounds an arbitrary registered RA thread
  satisfying the corresponding fixed-key contract. The two
  [list rules](Order/Thms.lean) can be used separately, even with
  new acquisitions between releases. At a block boundary the post
  slice for a reply is exactly the next holding assertion. Bind
  requires the usual finite support of continuations. For a named
  scheduler use the registered action bounds and the parallel
  theorem in [RARawTriples](../RARawTriples/Thms.lean).

The reservation hypothesis matters. If a heap satisfies a determinate
guard then a standalone §8.7 exhale can give it away. With just a
current representation of that heap at τ ≠ l, the RA release can
fork but then faults at the join into l.
[`release_without_view`](Separate/Thms.lean) refutes that translation
for **every** RA post whenever τ is outside the heap domain. This
is an obstruction for this protocol and bare representation. A
different encoding or additional initially owned views can change
the problem.

## Branches and loops across transfers

[Plan](Flow/Defs.lean) relates **actual trees** in the two thread
machines. A plan records the held locks at entry and at each possible
exit. Its rules are return, a block as above, sequential composition
(`Tree.bind`) and feedback (`Tree.dagger`). The continuation may
choose the next block from a reply. Locks can stay held across back
edges and their set can vary by loop state. Use empty acquisition and
release lists for ordinary code. The registry is fixed throughout.

[`plan_thread`](Flow/Thms.lean) takes a plan and **one triple for
the whole §8.7 tree**. It gives a registered RA thread with the same
result type. The pre `carry` and post `carried` represent the private
heap at τ and separate off the reserved views. With `retire = true`
they also admit disjoint zero heaps for retired histories. With
`retire = false` each block must exclude free.

- The heap post and each block body have finite support. The
  continuation and loop families on both machines have uniform
  finite support, as do the predicates on reserved views at each
  boundary. Lock identifiers need no permutation action.
  `fixed_reserves` supplies the last premise for constant sets.
- No support bound is needed for the **initial heap precondition**.
  No intermediate heap assertions, loop invariants or target
  triples occur in the plan. `plan_source` and `plan_target`
  independently derive admissible actions and supported code.
- `plan_parallel` composes two whole source triples on the named
  RA scheduler, with the same registry, family support and reply
  premises as `parallel`. `parallel_registered` also permits
  mixing fixed-key and key-changing clients. Both rules restore
  the shared `LockInv` on exit.

The new [cut rules](Cut/Thms.lean) recover the assertions missing
from a whole source triple. For each continuation k and reply x,
`needed k Q` collects the private heaps from which k(x) satisfies Q
in **every** frame. Renaming a run, its frame and its final bound
representative proves `supports_needed`. In `cut_iff`, the pinned
action discipline turns the composite triple into stepwise safety.
Removing the pending continuation leaves exactly its framed
precondition at every return. `feedback_iff` applies this argument
to one unfolding of the loop. The preconditions of the full loop
at all labels supply the invariant for the original `Thread.dagger`
rule. This argument covers silent rounds and infinite trees.

[The polling example](Poll/Thms.lean) takes a lock in one loop state.
The next state reads a guarded cell, releases the lock and tests
the reply. A rejected reply leads back to acquisition. `poll_plan`
builds the syntax witness independently of any heap assertions.
`poll_source` requires the guard to supply a value at the chosen
address and accepted values to meet the exit post beside an empty
private heap. `poll_thread` transfers that triple. The public client
below constructs a split with just one free lock and two polling
threads. Every paired return is (9, 9). A poll that never sees 9
need never return.

## What crosses a release

The scheduled triple gives a postcondition for each thread. The next
results describe the **actual store** and the value carried from one
owner to another in §§8.6–7 and 9.4(d).

| Step in the named machine | Effect |
| --- | --- |
| Former owner forks l | Copy the entire view U to fresh n. |
| Exhale the registered family | Insert the free bit. Memory stays in place. |
| Take the same family | Require and erase the bit. Memory stays in place. |
| New owner joins (l, ρ) | At l store the pointwise maximum of U and the arriving view T. Consume ρ. |

[Dispatch](Dispatch/Thms.lean) proves both directions for transfers and
memory operations. [`Handoff`](Handoff/Defs.lean) is this adjacent
sequence of four individual global steps. `handoff_iff`,
`handoff_exists` and `handoff_store` characterize it and give its
exact final store. Distinct present views suffice for existence.
The free bit alone does not certify ownership. Global release even
allows an already free lock. In the intended use the lock starts held.

[`handoff_owned`](Partition/Thms.lean) takes an initial split into
the current sender, current receiver and an arbitrary compatible
external frame. Partition the sender's heap into its private heap and
a disjoint guarded heap in the registered invariant. After fork the
lock part satisfies the registry. After join, the new owner sees its
private heap **and the very same guarded heap** at l. The sender
keeps its heap at n and the frame is unchanged. `fork_owned` and
`join_owned` also apply separately with different frames.

The read guarantee needs less. [`Visible`](Visible/Defs.lean) records
currency at **one** location. `visible_in_frame` derives it from
ownership, `publish` proves strict append by a current writer, and
`handoff_read` gives the exact set of next read replies. The reader
may arrive stale. Intervening steps that leave both the lock view and
the guarded history unchanged preserve visibility by `visible_of_eq`.
These lemmas give no guarantee that an intervening owner left a value
unchanged or that any particular thread runs next.

[`compare_reads`](Compare/Thms.lean) uses the post-write state from
[`SeparationComparison.History.after_write`](../SeparationComparison/History/Thms.lean).
Without the protocol a reader in that state can still select either
message. A handoff is possible, and after **every** such handoff a
read is enabled and returns exactly the new value. This is a comparison
of operations from a common state, without any scheduler fairness premise.

### Handoff at the two private keys

For the reservation protocol, [`Delivery`](Delivery/Defs.lean)
joins two actual exits in the named machine. The first tree is
`returnLock`, the second `borrow`. They share the intermediate
store and free bits. The sender has view U at τ, the lock T at l and
the receiver V at ρ. For three distinct present keys, the effects are

| Cell | After release | After acquisition |
| --- | --- | --- |
| Sender τ | U | U |
| Lock l | T ⊔ U | T ⊔ U |
| Receiver ρ | V | V ⊔ (T ⊔ U) |
| Every history | unchanged | unchanged |

Here ⊔ takes the pointwise maximum. [`copyJoin_store`](Move/Thms.lean)
eliminates the temporary key. [`return_exit` and `borrow_exit`](Transit/Thms.lean)
recover the original fork and join from **every** exit of each tree.
Conversely, two present views suffice for a release. Acquisition also
requires the free bit. These are operational conditions. They do not
certify that a thread owns the invariant.

- [`delivery_exists` and `delivery_store`](Delivery/Thms.lean)
  construct exits with distinct binders avoiding any finite set and
  give the final store independently of those choices. The receiver's
  key must differ from the lock key. The lock ends held.
- `delivery_owned` starts with a separated private sender and
  guarded heap current at τ, a reservation at l, a current private
  receiver at ρ and any compatible frame. At release l owns the
  guarded heap and satisfies the registered invariant. At acquisition
  the receiver owns **that same heap** beside its private heap and
  keeps the reservation. The sender retains its private heap and the
  identical frame survives.
- `delivery_read` only needs the sender to be current at the chosen
  address. A read at ρ after delivery is enabled and returns exactly
  the payload visible at τ. For a gap between the two executions,
  combine `return_visible`, `visible_of_eq`, `borrow_visible` and
  `visible_read_iff` if the lock view and addressed history survive
  the gap unchanged. These results make no claim about a scheduler
  running either whole tree uninterrupted.
- `compare_delivery` adds a reserved view in the frame of the
  unlocked history example. From the same post-write state, a read
  at ρ can select either value directly. After any delivery a read
  at **the same key ρ** gives just the new value. The example below
  constructs such a frame.

### Exact outcomes of a named critical read

[`named_read_iff`](NamedRead/Thms.lean) describes a whole
`reservedBlock g τ [i] [i] (headRead x)` running without peer
steps on the pinned `lockMachine g.locks`. Start with a
well-formed store, a known set of free locks F, views U and T
at the distinct caller and lock keys, and a history H at x.
There is **no premise that either view is current**.

1. Lock i must be free. Acquisition advances the caller to U ⊔ T.
2. Choose any occupied timestamp t of H at or after
   max(U.ts x, T.ts x). If that message contains payload v and
   published view V, the read returns v and imports V.
3. Release leaves **both** keys at U ⊔ T ⊔ V. All other cells,
   every history and the initial free bits are unchanged.

These conditions are necessary and sufficient for the given reply
**and final store**, up to the names of the temporary copies.
`named_read_store` extracts the message from any exit.
`named_read_message` realizes each choice with two distinct
binders fresh for any prescribed finite set. If either input
view already sees the last message, only that timestamp qualifies.
If both are stale, taking the lock alone need not force the newest
message. The test works even without an ownership split. A valid
split in which the lock owns x gives currency via `visible_in_frame`.

For a concrete failure of currency, [`stale_lock`](NamedRead/Thms.lean)
uses the [unlocked write](../SeparationComparison/History/Thms.lean)
from `compare_delivery`. Here the raw writer bypasses the lock
while its bit is free. The lock and reader both still see timestamp
zero at x. From the same successor of that write, a complete named
critical section can return either payload. The bit alone does not
maintain the ownership invariant. In `compare_delivery` the writer
holds the lock and publishes its view before the next acquisition.

Well-formedness supplies a message at the larger input timestamp
(`merged_message`). Thus [`named_read_completes`](NamedRead/Thms.lean)
reduces **existence of an uninterrupted exit** to membership in F.
For the one-cell [allocation example](#allocation-before-acquisition),
[`named_allocation_iff` and `named_allocation_completes`](NamedAllocation/Thms.lean)
give exactly the same payload and completion tests. The additional
private history remains in this second program. Neither test
asserts lock fairness or bounds the time to a scheduled exit.

## Histories and the limits of heap assertions

- [`history_prefix`, `scheduled_prefix`](Growth/Thms.lean) work even
  without thread triples, under the registered action discipline and
  with a global free-lock component. Every old timestamp keeps its
  payload and published view. Every inserted message is stamped at
  its own location. A stale write can fill a gap. `messages_iff`
  characterizes preservation of the §9.4(e) one-location protocol
  exactly by the old invariant and permission for the inserted values.
- [`lock_observes_heap`, `indistinguishable`](Limits/Thms.lean)
  show why this does not turn §9.4(d) heap assertions into general
  history assertions. Initializing to 1 and writing 1 over 0 give
  the same current heap. Only the former satisfies the protocol
  requiring 1 in **every** message.
- [`indexed_not_functional`](Limits/Thms.lean) addresses the proposed
  §11.4 variant in which the thread keeps its key. For **any** nonempty
  heap assertion G, a family accepting every exact representation of
  G indexed by its view key fails even `Fam.Functional`. Put one heap
  beside two zero views. Either view can accompany the same histories
  in a part of that whole. The two replies differ. Thus the proposed
  family cannot meet the pinned release or single-index registry rules
  unmodified. This does not rule out adding a unique ownership token
  or changing the protocol.

## Boundaries

- A plan can choose among registered transfers at run time.
  It cannot create new lock families, return a lock without
  a reservation or use arbitrary ghost actions in a heap block.
  It transfers §8.7 contracts. For §8.8 use the section rule or
  the [whole-thread criteria](#agreement-for-whole-threads).
  Knowledge-dependent posts and equality of known-name states
  are outside these results.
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

#check scheduled_prefix
#print axioms handoff_owned
#print axioms compare_reads
#print axioms indexed_not_functional

example :
    let g := cellRegistry (0 : ℕ) 2
    let M := Machine.lockMachine g.locks
    ∃ s a z, Handoff g () 1 s ∅ a z ∧
      (∃ t, M.Step (memOp One ⟨.read, (1, 2)⟩) (s, Free.some ∅) ∅ (Tree.ret (.num 7)) t) ∧
      (∀ b, (∃ t, M.Step (memOp One ⟨.read, (0, 2)⟩) z ∅ (Tree.ret b) t) ↔ b = .num 9) := by
  obtain ⟨s, _, raw, ⟨a, z, hand⟩, sync⟩ := compare_reads (l := 0) (ρ := 1) (x := 2)
    (by decide) (by decide) (by decide) 7 9 (SepAlg.join_emp _)
  refine ⟨s, a, z, hand, raw _ (.inl rfl), fun b => ?_⟩
  exact (sync a z hand ∅ b).trans (and_iff_right rfl)

#print axioms registered_retired
#print axioms parallel_reacquire

-- Two private cells point at the same guarded data cell.
example :
    letI : SepAlg (RA.WStore ℕ (Val ℕ) × Free Unit) := (Machine.lockAlg (𝔸 := ℕ)).toSepAlg
    let h := Heap.single (3 : ℕ) (.num 9)
    let g := fixedRegistry 0 h
    let P := fun x => SepAlg.star {Heap.single x (.name 3)} (zeros ℕ)
    let Q := result (SepAlg.starPost (readBack (.num 9 : Val ℕ)) (zeros ℕ))
    let start := SepAlg.star (Machine.up Unit (SepAlg.star (pre 1 (P 4)) (pre 2 (P 5))))
      (Machine.LockInv g.locks)
    (∃ w, (w, Free.some {()}) ∈ start) ∧
      (Machine.lockMachine g.locks).Triple
        (g.sched.inter (freeThenRead 0 1 4 3 h) (freeThenRead 0 2 5 3 h)) start
        (SepAlg.starPost (Machine.upPost Unit (Machine.parPost ℕ Q Q)) (Machine.LockInv g.locks)) := by
  let h := Heap.single (3 : ℕ) (.num 9)
  have priv (x : ℕ) : Heap.single x (.name 3) ∈ SepAlg.star {Heap.single x (.name 3)} (zeros ℕ) :=
    ⟨_, SepAlg.emp, rfl, fun _ => .inl rfl, SepAlg.join_emp _⟩
  constructor
  · apply parallel_initial (fixedRegistry 0 h) () 1 2 (k := h) (priv 4) (priv 5) rfl
    all_goals simp [fixedRegistry, h, Heap.single, Heap.set, Heap.empty, Heap.union, Finset.disjoint_left]
  · exact parallel_reacquire 0 1 2 4 5 3 h (.name 3) (.name 3) (.num 9) (by simp [h, Heap.single_val])

#print axioms tracked_at_iff
#print axioms tracked_one_iff
#print axioms pointer_known

example :
    (tracked ℕ).Triple (trackedSection (LockNames.listFam 2) (headRead 2))
      {(Heap.empty, Kn.some {7})} (Machine.knPost (exceptName 3)) :=
  (pointer_known 2 3 (by decide) {7}).mpr (by decide)

open scoped Pointwise

-- A whole §8.8 section with arbitrary free operations.
example (F : Fam ℕ Unit (Heap ℕ)) (hf : F.Determinate)
    (c : Tree (heapSig ℕ).R (Val ℕ)) (P : Set (Heap ℕ)) (Q : Set (Val ℕ × Heap ℕ))
    (s t : Finset ℕ) (hs : Nom.Supports (↑s : Set ℕ) c) (ht : Nom.Supports (↑t : Set ℕ) Q)
    (h : (tracked ℕ).Triple (trackedSection F c) (Machine.kn P) (Machine.knPost Q)) :
    (raLockM ℕ (Val ℕ) One).Triple (locked (El := One) (i := ()) (resource 0 F) 0 c 1)
      (pre 1 (SepAlg.star P (zeros ℕ))) (result (SepAlg.starPost Q (zeros ℕ))) :=
  (translate_retired 0 1 hf hs ht (untrack_section hf hs ht h)).triple

#print axioms plain_implies_tracked
#print axioms covered_iff
#print axioms covered_plan

-- The list can lend an arbitrary hidden name, even on the second take.
example (Q : Set (Val ℕ × Heap ℕ)) (t : Finset ℕ) (ht : Nom.Supports (↑t : Set ℕ) Q) :
    let c := trackedSection (LockNames.listFam (2 : ℕ)) (headRead 2)
    let d := c.bind fun _ => c
    (tracked ℕ).Triple d (Machine.kn {Heap.empty}) (Machine.knPost Q) ↔
      (heapThreads ℕ).Triple (plain d) {Heap.empty} Q := by
  let c := trackedSection (LockNames.listFam (2 : ℕ)) (headRead 2)
  have hc : Machine.Acts (coveredAct false ∅) c :=
    covered_section (LockNames.listFam_determinate 2)
      (fun _ => Machine.Acts.op (by intro e; cases e)) (by simp)
  have hs := supports_trackedSection (LockNames.listFam (2 : ℕ)) (supports_headRead 2)
  have hd := Tree.supports_bind (d := fun _ => c) hs (fun π h _ => hs π h)
  rw [Set.union_self] at hd
  exact covered_iff (hc.bind (fun _ => hc)) hd ht

#print axioms allocation_alias_exit
#print axioms named_allocation_read

-- The post ignores knowledge. It compares the pointer read from cell 2
-- with the address of the sole private cell. Both blocks relinquish all locks.
example (r : Bool) :
    let g := cellRegistry (0 : ℕ) 2
    let c := allocateThenTake (2 : ℕ)
    let d := reservedAllocateThenTake 0 1 (2 : ℕ)
    Plan g 1 r ∅ (fun _ => ∅) (plain c) d ∧
      (tracked ℕ).Triple c (Machine.kn {Heap.empty}) (Machine.knPost (privateFresh ℕ)) ∧
      ¬ (heapThreads ℕ).Triple (plain c) {Heap.empty} (privateFresh ℕ) ∧
      ¬ (raLockM ℕ (Val ℕ) One).Triple d (carry g 1 r {Heap.empty} ∅)
        (carried g 1 r (privateFresh ℕ) (fun _ => ∅)) :=
  ⟨allocation_plan 0 1 2 r, allocation_known 2, allocation_plain 2,
    allocation_ra (by decide) (by decide) (by decide) r⟩

-- Every bound name, including the allocation result, is excluded
-- if the initial global store already has a history at 2.
example {w : RA.WStore ℕ (Val ℕ)} {y : RA.WStore ℕ (Val ℕ) × Free Unit}
    {H : RA.Hist ℕ (Val ℕ)} {B : Finset ℕ} {a : ℕ}
    (hx : w.val.val 2 = some (.hist H))
    (e : (Machine.lockMachine (cellRegistry (0 : ℕ) 2).locks).Exits
      (reservedAllocateThenTake 0 1 2) (w, Free.some {()}) B (.name a) y) : a ∉ B := by
  have h := (named_allocation_read hx e).2.1
  simpa [Val.supp_name] using h

#print axioms named_read_iff
#print axioms named_allocation_completes

-- Cell 2 already points at 3 in the named store. The lock and
-- caller have zero views at 0 and 1. A complete execution exists.
example (D : Finset ℕ) :
    let h := Heap.single (2 : ℕ) (.name 3)
    let w : RA.WStore ℕ (Val ℕ) := ⟨initial {0, 1} h, initial_wf _ _⟩
    ∃ B y, Disjoint B (insert 3 D) ∧
      (Machine.lockMachine (cellRegistry 0 2).locks).Exits
        (reservedAllocateThenTake 0 1 2) (w, Free.some {()}) B (.name 3) y := by
  let h := Heap.single (2 : ℕ) (.name 3)
  let w : RA.WStore ℕ (Val ℕ) := ⟨initial {0, 1} h, initial_wf _ _⟩
  let H := RA.Hist.empty.add 0 (Val.name (3 : ℕ), RA.View.zero (𝔸 := ℕ))
  have hu : w.val.val 1 = some (.view RA.View.zero) := by simp [w, initial]
  have ht : w.val.val 0 = some (.view RA.View.zero) := by simp [w, initial]
  have hx : w.val.val 2 = some (.hist H) := by simp [w, initial, h, H, Heap.single_val]
  apply (named_allocation_iff (by decide) hu ht hx (insert 3 D)).mpr
  exact ⟨by simp, 0, RA.View.zero, by simp, by simp [H]⟩

#print axioms guarded_read_exit
#print axioms guarded_read_fault
#print axioms guarded_read_all

-- The private view is 1 and the guard view is 0. The alias at 3 fits.
example :
    (tracked ℕ).Triple (trackedSection (LockNames.listFam 2) (headRead 2))
      {(Heap.empty, Kn.some ∅)} (Machine.knPost (exceptName 3)) ∧
    ¬ (raLockM ℕ (Val ℕ) One).Triple
      (locked (El := One) (i := ()) (resource 0 (LockNames.listFam 2)) 0 (headRead 2) 1)
      (pre 1 {Heap.empty}) (result (exceptName 3)) :=
  ⟨(pointer_known 2 3 (by decide) ∅).mpr (by decide),
   (pointer_ra 2 3 0 1 (by decide) (by decide) (by decide) (by decide)).not.mpr (by decide)⟩

#print axioms bracket_iff
#print axioms keepKey_thread
#print axioms enter_retired

open SSA.Nom SSA.SepAlg SSA.Machine

-- Two named locks, with separate view keys and singleton guards.
noncomputable def two : Registry ℕ Bool (fun _ : Bool => Unit) where
  inv i := fixedHeap (if i then Heap.single 4 (.name 3) else Heap.single 3 (.num 9))
  key i := if i then 1 else 0
  sort i := i
  index _ := ()
  inj := fun _ _ h => congrArg Sigma.fst h

-- Both locks remain held when the innermost section reads the outer cell.
example :
    let Q := readBack (.num 9 : Val ℕ)
    (raLockM ℕ (Val ℕ) (fun _ : Bool => Unit)).Thread (Registered two)
      (enterStack two (headRead 3) false [true] 2) (pre 2 {Heap.empty}) (result Q) := by
  let Q := readBack (.num 9 : Val ℕ)
  have ht : Supports (↑(∅ : Finset ℕ) : Set ℕ) Q := by
    refine supports_set fun π _ p hp => ⟨?_, ?_⟩
    · change π • p.1 = _
      rw [hp.1]
      rfl
    · change π • p.2 = _
      rw [hp.2]
      exact NomSepAlg.smul_emp π
  have hs := supports_headRead (3 : ℕ)
  refine enter_exact two false [true] 2 hs ht (Acts.op (by intro e; cases e))
    ((stack_iff two [false, true] hs ht).mpr ?_)
  let G := guard (two.inv false)
  have ht' : Supports (↑(∅ ∪ (two.inv false).s) : Set ℕ) (starPost Q G) := by
    rw [Finset.coe_union]
    exact supports_starPost ht (supports_guard _)
  apply Triple.frame ht' (supports_guard (two.inv true))
  refine LocalAct.triple Heap.w1 (heap_localAct _) ht' ?_
  rintro w ⟨p, k, hp, hk, hj⟩
  have hx : k.val 3 = some (.num 9) := by
    change k.val = (Heap.single (3 : ℕ) (.num 9)).val at hk
    simp [hk, Heap.single_val]
  have hv := Heap.join_val (join_comm hj) hx
  refine ⟨by rw [SSA.step_read, hv]; exact Option.some_ne_none _, ?_⟩
  intro O B b z ho hm hb _ _
  obtain ⟨_, rfl, rfl⟩ := SSA.read_mem hv ho hm hb
  exact ⟨p, k, ⟨rfl, hp⟩, hk, hj⟩

#print axioms block_iff
#print axioms block_exact
#print axioms block_retired
#print axioms release_without_view

-- Acquire false, then true. Free a private cell. Release false, then true.
example :
    let c := Tree.op (⟨.free, 5⟩ : (heapSig ℕ).Act)
    let P := SepAlg.star {Heap.single 5 (.num 4)} (zeros ℕ)
    let Q := starPost {z : Tick × Heap ℕ | z.2 = Heap.empty} (zeros ℕ)
    (raLockM ℕ (Val ℕ) (fun _ : Bool => Unit)).Thread (Registered two)
      (reservedBlock two 2 [false, true] [true, false] c) (pre 2 P) (post 2 Q) := by
  let P : Set (Heap ℕ) := {Heap.single 5 (.num 4)}
  let Q := {z : Tick × Heap ℕ | z.2 = Heap.empty}
  have hp : Supports (↑(supp (𝔸 := ℕ) (Heap.single (5 : ℕ) (.num 4))) : Set ℕ) P :=
    supports_set fun π hf _ h => by rw [Set.mem_singleton_iff.mp h, supp_supports _ π hf]; rfl
  have ht : Supports (↑(∅ : Finset ℕ) : Set ℕ) Q := RA.supports_snd_mem (supports_emp (W := Heap ℕ))
  have hs := Tree.supports_op (supp_supports (𝔸 := ℕ) (⟨.free, 5⟩ : (heapSig ℕ).Act))
  have h := block_retired two 2 [false, true] [true, false] ∅ ∅
    (by decide) (by decide) (by simp) (by simp) (by decide) hs hp ht
  rw [holding_empty, heldPost_empty] at h
  apply h
  apply (block_iff two _ _ hs ht).mpr
  have h₁ := supports_guard (two.inv false)
  have h₂ := supports_guard (two.inv true)
  have hq := supports_starPost ht h₁
  rw [← Finset.coe_union] at hq
  have tr := Triple.frame hq h₂ (Triple.frame ht h₁ (heap_free (5 : ℕ) (.num 4)))
  rw [swap_posts] at tr
  exact tr

#print axioms cut_iff
#print axioms feedback_iff
#print axioms plan_thread
#print axioms plan_parallel
#print axioms poll_source
#print axioms poll_plan

-- Both callers wait for 9, releasing and retrying on all other values.
def isNine (v : Val ℕ) := decide (v = .num 9)

example :
    letI : SepAlg (RA.WStore ℕ (Val ℕ) × Free Unit) := (lockAlg (𝔸 := ℕ)).toSepAlg
    let g := cellRegistry (0 : ℕ) 3
    let run := fun τ => Tree.dagger (reservedPoll g () 3 τ isNine) false
    let start := star (up Unit (star (pre 1 {Heap.empty}) (pre 2 {Heap.empty}))) (LockInv g.locks)
    let finish := fun τ => post τ (readBack (.num 9 : Val ℕ))
    (∃ w, (w, Free.some {()}) ∈ start) ∧
      (lockMachine g.locks).Triple (g.sched.inter (run 1) (run 2)) start
        (starPost (upPost Unit (parPost ℕ (finish 1) (finish 2))) (LockInv g.locks)) := by
  let g := cellRegistry (0 : ℕ) 3
  constructor
  · apply parallel_initial g () 1 2 (p := Heap.empty) (q := Heap.empty)
      (k := Heap.single 3 (.num 9)) rfl rfl
    · intro y
      simp [Heap.single_val]
    all_goals simp [g, cellRegistry, Heap.single, Heap.set, Heap.empty, Heap.union, Finset.disjoint_left]
  have hr : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) isNine := by
    intro π _ v
    change isNine v = isNine (π • v)
    cases v <;> simp [isNine]
  have hq : Supports (↑(∅ : Finset ℕ) : Set ℕ) (readBack (.num 9 : Val ℕ)) := by
    refine supports_set ?_
    rintro π _ ⟨v, h⟩ ⟨rfl, rfl⟩
    exact ⟨rfl, NomSepAlg.smul_emp π⟩
  have tr τ := poll_thread g () 3 τ hr hq (by
    intro h hh
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp ((hh 3).mpr rfl)
    exact ⟨v, hv, fun hit => ⟨of_decide_eq_true hit, rfl⟩⟩)
  exact parallel_registered g (K := supp (g.family ())) (fun _ => Finset.Subset.refl _)
    (fun _ _ _ => rfl) (tr 1) (tr 2)

#print axioms copyJoin_store
#print axioms delivery_owned
#print axioms delivery_read
#print axioms compare_delivery

-- The stale read and the read following delivery both use key 2.
example :
    let g := cellRegistry (0 : ℕ) 3
    let M := lockMachine g.locks
    ∃ s C B z, Delivery g () 1 2 s ∅ C B z ∧
      (∃ t, M.Step (memOp One ⟨.read, (2, 3)⟩) (s, Free.some ∅) ∅ (Tree.ret (.num 7)) t) ∧
      (∀ b, (∃ t, M.Step (memOp One ⟨.read, (2, 3)⟩) z ∅ (Tree.ret b) t) ↔ b = .num 9) := by
  let h := Heap.single (3 : ℕ) (.num 7)
  let f : RA.WStore ℕ (Val ℕ) := ⟨initial {0} Heap.empty, initial_wf _ _⟩
  let w : RA.WStore ℕ (Val ℕ) := ⟨initial ({1, 2} ∪ {0}) (h.union Heap.empty), initial_wf _ _⟩
  have hj : Join (SeparationComparison.History.initial 1 2 3 7) f w :=
    initial_join {1, 2} {0} h Heap.empty (by simp [h, Heap.single, Heap.set, Heap.empty])
  have key : f.val.val 0 = some (.view RA.View.zero) := by simp [f, initial]
  obtain ⟨s, _, raw, ⟨C, B, z, hand⟩, sync⟩ :=
    compare_delivery (by decide) (by decide) (by decide) 7 9 hj key
  exact ⟨s, C, B, z, hand, raw _ (.inl rfl), fun b => (sync C B z hand ∅ b).trans (and_iff_right rfl)⟩

#print axioms stale_lock

-- An unsynchronized writer at 1 leaves *both* the lock at 0
-- and the reader at 2 stale. The free bit by itself gives no
-- currency. No ownership split is asserted after the write.
example (D : Finset ℕ) :
    let g := cellRegistry (0 : ℕ) 3
    ∃ w : RA.WStore ℕ (Val ℕ), ∀ v, v = Val.num 7 ∨ v = Val.num 9 →
      ∃ B z, Disjoint B D ∧ (lockMachine g.locks).Exits
        (reservedBlock g 2 [()] [()] (headRead 3)) (w, Free.some {()}) B v z := by
  let h := Heap.single (3 : ℕ) (.num 7)
  let f : RA.WStore ℕ (Val ℕ) := ⟨initial {0} Heap.empty, initial_wf _ _⟩
  let w : RA.WStore ℕ (Val ℕ) := ⟨initial ({1, 2} ∪ {0}) (h.union Heap.empty), initial_wf _ _⟩
  have hj : Join (SeparationComparison.History.initial 1 2 3 7) f w :=
    initial_join {1, 2} {0} h Heap.empty (by simp [h, Heap.single, Heap.set, Heap.empty])
  have key : f.val.val 0 = some (.view RA.View.zero) := by simp [f, initial]
  obtain ⟨s, _, choices⟩ := stale_lock (by decide) (by decide) (by decide) 7 9 hj key rfl D
  refine ⟨s, fun v hv => ?_⟩
  obtain ⟨B, z, hd, ex⟩ := choices v hv
  exact ⟨B, _, hd, ex⟩
```
