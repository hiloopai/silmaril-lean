# Atomic locations in SSA and Sail

**Neel Krishnaswami** designed the atomic stage of *ssa-v2*. The reference
is `notes/concurrent/ra/cas.md` §§1–3 and §8.2 item 5, table (8), at
`e12336bd2bf1086fc0c25a4b0fdf748215ba19a5`. See the
[original pin and third-party credits](../../../../NOTICES/KrishnaswamiSSA/README.md).
The [caller rules][callers] and [word comparison][word] are new to Silmaril.
See [the step-one pool and native RA world](cas-world-bridge.md) for the
corrected §4.5 argument and both snapshot obstructions.
For the two contenders and exclusive unlock in §§6 and 7.1, see
[When must compare-and-swap write?](cas-winners.md).

## Four operations on one shared location

A cell records a fraction, a protocol family `Q`, and the beginning of
the history. The assertion `atE` hides that timestamp. Each formula
`Q(v)` describes a resource associated with value `v`. A resource
taken by the operation becomes available to the caller. A resource put
by the operation must come from what was taken together with the caller's
frame. These are logical transfers, separate from the returned bits.

| Operation | Required ownership | Reply and resulting ownership | Take → put |
| --- | --- | --- | --- |
| `alloc_at(w)` | Empty. Every `Q(u)` must be precise. | Fresh name `l`, whole cell for `Q` | Empty → `Q(w)` |
| `cas(l,w,d)` | Any fraction of the cell | Same fraction. Right unit on success, left `y ≠ w` on mismatch with `Q(y)` satisfiable | Success takes `Q(w)` and puts `Q(d)`. Mismatch transfers nothing. |
| `xchg(l,d)` | Any fraction | Same fraction and old value `y` | `Q(y)` → `Q(d)` |
| `unshare(l)` | Whole cell | Old value `y` and ordinary heap ownership `l ↦ y` | `Q(y)` → empty |

## Using the four clauses in the calculus

Import `Silmaril.SSA.CASStage.Thms`. All four specifications, the
operation family `aSpecs` and the moded relation `aSafety` come from
[Krishnaswami's stage][safety] at
`ba3d87698082dbf9c06f1f019977db8371870361`.
In `SSA.Designated.RAV.Atomic`, [`StageOps`][ops] supplies
`xchgSpec`, `casSpec` and their `aPart` clauses. [`StageAlloc`][alloc]
supplies `allocAtSpec`, `unshareSpec` and their clauses.
These are ordinary instances of the calculus's operation rule.
The ghost argument is unit. Only allocation is fresh among the four.
The fraction in a CAS or exchange annotation must be represented by
an actual cell, so only positive fractions at most one can be held.

The new [caller rules][callers] live in `SSA.CASStage`. Let `F` be the
frame before the operation and `G` the desired frame on CAS success.
At each environment, separating conjunction `∗` uses the actual
join of logical parts. The operation premise `OpSpec.Exch` quantifies
over **every** result, even results that the postcondition rules out.

| Caller rule | Resource obligation or construction |
| --- | --- |
| `alloc_exchange_iff`, `alloc_reserved` | Split `Q(w)` out of the frame for every result name. In particular, reserve `Q(w) ∗ F` to keep `F`. The precision premise is separate. |
| `exchange_iff`, `cas_reserved` | For `rest F G`, the entire exchange is equivalent to `Transfer`, the input-context entailment `F ∗ Q(w) ⊢ Q(d) ∗ G`. Reserving `Q(d)` lets the caller recover `Q(w)` on success. |
| `xchg_reserved` | Reserve `Q(d) ∗ F` and get `Q(y) ∗ F` for the returned value. |
| `unshare_exchange_iff`, `unshare_recover` | Use `F ∗ Q(y)` to establish the outgoing frame. The postcondition separately returns the ordinary points-to assertion. |

### Branch facts and a returning instruction

`hit_iff` and `miss_iff` extend the [unframed case lemmas][cases]
to the postcondition with `rest F G`. Use `branches_iff` to prove a continuation assertion by
checking only the hit and legal misses. `derive_cas` builds a derivation
in `SSA.Lockset.Ref.CDerOn` with operation and consequence enabled.
`valid_cas` proves the corresponding step of RA validity from the
validity of the continuation. Neither requires equality laws or an
SC model of the atomic stage.

On a miss the protocol fact is pure. On a hit the exchange itself
witnesses that the protocol of the expected value was satisfiable.
`learn_iff` shows that adding this fact to `G` costs nothing.
`readback_iff` recovers satisfiability for the observed value on
**both** branches. This justifies any pure property entailed by the
protocol, including in the case of a stale observation.

`cas_empty_iff` gives an exact test for empty incoming and outgoing
frames. The expected protocol must entail the desired one at every
environment. Under that test `cas_preserve` works for any unchanged
frame. This does not make same-value CAS a read-only effect. See
[discarding CAS](cas-discard.md).

`return_op` constructs a derivation and proves RA validity for the
term that performs an operation and jumps to the exit with its
result. `return_alloc` also gives the exit a freshness assertion.
The [caller client][caller] constructs these proofs for all four
operations, including same-value CAS. The validity proof is at `aPart`. Even a
total-mode typing here gives no RA termination or fairness guarantee.

## Relating word steps

Import `Silmaril.Machine.MemInterface.V2.Sail.CASStage.Thms`.
In `Silmaril.Machine.MemInterface.V2.Sail.CASStage`, pair one nominal
location with one aligned, in-range [Sail word][atomic]. `encode` embeds
its unsigned 32 bits in `Val.num` injectively. `reply` converts the old
word into SSA's tagged result. `Step` uses the actual
[atomic RA machine][machine], with no fresh names. Either Sail exchange
maps to SSA exchange.

* `Agrees` requires a mapped word and a consecutive nominal history
  whose last value encodes that word. The caller must have seen at least
  the first timestamp.
* `lift_sc`, `lift_tso` and `lift_ra` construct a source step and restore
  agreement. The first timestamp stays fixed and the caller's view grows.
  TSO uses the shared heap at the locked step, with the issuer's FIFO
  empty. RA uses the actual four-byte coherence test and final memory.
* `read_of_step` recovers the shared old word for every writing step.
  On mismatch it suffices that the observer has caught up to the last
  timestamp. `ra_reply_iff` gives the exact test on a ready Sail word
  even for observers that are behind.

The [client][client] proves that SSA can both fail and succeed from one
state after two updates. No Sail RA state admits both old-word replies
for that command. See [CAS outcomes](cas-outcomes.md) for the history.

Import [`CASStage.Protocol.Thms`][protocol] on the Sail side to connect
the two APIs. `observed_reply` recovers the encoded old word from
either tag. Given the encoded expected operand, `readback_reply`
equates the typed assertion at that reply with the cell and the
selected frame, plus satisfiability of the old word's protocol.
A byte update alone does not establish this assertion.

## When does visibility match?

For the latest-message outcome constructed by the bridge, `LatestViews`
records the source thread view and the new last publication. Consider a
payload outside the word and a source name distinct from the lock word.
Suppose their incoming thread timestamps agree at `v` and their prior
publications agree at `p`. Write `j = max(v,p)`.

| Operation | SSA thread, publication | Sail RA thread, publication | Both agree exactly when |
| --- | --- | --- | --- |
| Successful CAS or acquire exchange | `j, j` | `j, p` | `v ≤ p` |
| Release exchange | `j, j` | `v, j` | `p ≤ v` |
| Latest CAS mismatch | `j, p` | `v, p` | `p ≤ v` |

`payload_iff` proves the last column pointwise. Thus matching words alone
is insufficient for transferring arbitrary payload assertions. The comparison
does not identify the machines' timestamps, events, or whole executions.
Allocation and unshare change ownership and lifetime. Neither is an
`AtomicWord` command. The bridge assumes the association of an allocated
word with a name and does not implement either lifecycle transition.

## Reproduce the proofs

```sh
root=Silmaril.Machine.MemInterface.V2.Sail.CASStage.Protocol.Thms
make check CHECK_TARGETS="+$root"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/cas-stage/Caller.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/cas-stage/Word.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/cas-stage/Audit.lean
lake env leanchecker --fresh "$root"
```

[word]: ../../../../Silmaril/Machine/MemInterface/V2/Sail/CASStage/Thms.lean
[atomic]: ../../../../Silmaril/Machine/MemInterface/V2/Sail/AtomicWord/README.md
[machine]: ../../../../Silmaril/SSA/Krishnaswami9BA/RA/Atomic/Act/Defs.lean
[client]: ../../../../tests/ssa/cas-stage/Word.lean

[callers]: ../../../../Silmaril/SSA/CASStage/Thms.lean
[caller]: ../../../../tests/ssa/cas-stage/Caller.lean
[protocol]: ../../../../Silmaril/Machine/MemInterface/V2/Sail/CASStage/Protocol/Thms.lean
[safety]: ../../../../Silmaril/SSA/KrishnaswamiStageClauses/RA/Atomic/StageSafety/Thms.lean
[ops]: ../../../../Silmaril/SSA/KrishnaswamiStageClauses/RA/Atomic/StageOps/Thms.lean
[alloc]: ../../../../Silmaril/SSA/KrishnaswamiStageClauses/RA/Atomic/StageAlloc/Thms.lean
[cases]: ../../../../Silmaril/SSA/KrishnaswamiStageClauses/RA/Atomic/StageOps/Cases/Thms.lean
