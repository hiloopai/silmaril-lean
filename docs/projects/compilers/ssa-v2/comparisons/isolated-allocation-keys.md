# Base S2 · Proving the comparison for an isolated heap cell

**Neel Krishnaswami**, *ssa-v2*, [notice][notice], revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. Compare
`notes/lab-assertions.md` §§4.8, 4.10 and 6.1,
`notes/lab-assertions-{theory,proof}.md` §1.3,
and `lean/SSA/Ref/{Sound,Replace}.lean`. These are new syntactic proofs.

**The producer equation holds for isolated outputs across empty-heap
location inhales, observations at fixed keys, and unrestricted
observations in read-only stages.** The program may temporarily store
a pointer to an added parameter. Only its *allocated keys* have to
avoid that parameter. No incoming pointer, extra cell or separating
exit test is needed.

| Claim | [Public API in `SSA.BasePreservation.AllocationKeys`][api] |
| --- | --- |
| One ordinary total typing at the substituted exit, at **any** grade | [`retype`][compare] derives total nonblocking at the stronger exit. Require an input supported by the old parameters, [`Allocated` and `Check false`][defs]. The code can depend on the new parameters. No output uniqueness needed here. |
| An exact producer with a unique result and heap per witness | `equation` proves the original comparison after any substitution given the ordinary substituted typing. An optional typed edit may supply the code check. [`ProducerTest.call`][producer] composes with arbitrary typed callers. |
| [Uniformly isolated outputs][isolated] | `isolated` derives `ProducerTest.fresh` from the code check and `ProtectedNames.trial`. `edited` also accepts an edit and any postcondition promising an allocated witness. |
| Actual instance of the earlier residual | [`Overwrite.remaining`][coverage], [`Overwrite.trial`][example] and `Overwrite.comparison` prove membership, the premise and the conclusion for every numeral. |

## Why the inference works

The source proof strengthens freshness on entry by consequence. The
producer premise of replacement needs stronger freshness **on return**.
For an isolated output, deleting the private cell removes every occurrence
of its key from the result and heap. In particular the key is owned.
Thus proving that the output owns no extra parameter key suffices.
The [induction][replay] intersects input and exit assertions with this
condition. It does not change the term or limit the original derivation.

* At [allocation][actions], use the fresh rule even if the old proof
  used ordinary allocation. Reads and writes keep the same key. A
  write can store any pointer. Exhale can only remove keys.
* At [observation][observe], either the heaps have the same domain at
  each fixed environment and witness, or the continuation up to the
  local exit is read-only. In the second case reconstruct a read-only
  proof, then retain the actual heap by invariance. Binding that exit
  to a label allows subsequent writes.
* [Location inhale of the empty heap][inhale] introduces no key.
  The derivation also types generation here. Their equation supplies
  nonblocking to the unchanged inhale, including in the paired rules.

The assumptions are the five original `Std.specs`, empty equation
table, `HeapTypicality.effects` and infinite decidable names.
The proof admits loops, active invariance and both changes of effect.
A parallel head has no syntax-directed total rule. No parallel equation
or threaded inference is added.

**Still open.** In the isolated class, an inhale of a different kind,
or an observation with varying keys before a write, can fall outside
the code test even after every allowed edit. This proof supplies no
counterexample or unrestricted S2 theorem.

## Public client

The second program inhales an arbitrary address, stores its pointer in
a new cell, observes the cell with unknown contents, writes a numeral
through the observed address and returns unit. Any pointer is permitted
at the observation, so the earlier [support test][previous] fails even
after edits. The output is the isolated numbered cell.

```lean
import Silmaril.SSA.BasePreservation.AllocationKeys.Thms

open SSA SSA.Ref SSA.Std SSA.BasePreservation Escape AllocationKeys

-- Pass an observation's result to a downstream label. The footprint
-- need not have fixed keys. The label may write, allocate or free.
example {Γ : Ctx sig} (p : Parameters.Code ℕ Γ) (B : sig.Ty)
    (t : RTm (model ℕ) Γ (.arr p.A) (.lab (.arr B))) (P : Assn (model ℕ) (B :: Γ))
    (shape : p.c = .slet t (.observe B P (.app .stoup (.var .z))))
    (ht : Check false t) (hq : Allocated p.P p.Q) (d : Proven (ProtectedNames.trial p)) :
    Proven (ProducerTest.fresh p) := by
  apply edited (.same _) hq _ d
  rw [shape]
  exact ⟨ht, .inl trivial⟩

-- This active observation is followed immediately by a write.
-- The guard fails at every added location and the comparison holds.
example (k y : ℕ) :
    let p := Overwrite.code ℕ k
    ProducerTest.Escaping p ∧ IsolatedCell.Remaining p ∧ Proven (ProtectedNames.trial p) ∧
      ¬ IsolatedCell.Detects p.Q (Subst.ofRen (Ren.wk (A := Addr))) ((), y) ∧
      Proven (ProducerTest.fresh p) :=
  ⟨Overwrite.live ℕ k, Overwrite.remaining ℕ k, Overwrite.trial ℕ k,
    IsolatedCell.allocation_blind ℕ k y, Overwrite.comparison ℕ k⟩
```

```sh
mod=Silmaril.SSA.BasePreservation.AllocationKeys.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
make check CHECK_TARGETS="+$mod"
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../../Silmaril/SSA/BasePreservation/AllocationKeys/Thms.lean
[defs]: ../../../../../Silmaril/SSA/BasePreservation/AllocationKeys/Defs.lean
[compare]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/AllocationKeys/Comparison.lean
[actions]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/AllocationKeys/Actions.lean
[observe]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/AllocationKeys/Observations.lean
[inhale]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/AllocationKeys/Names.lean
[replay]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/AllocationKeys/Replay.lean
[coverage]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/AllocationKeys/Coverage.lean
[example]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/AllocationKeys/Example.lean
[producer]: base-producer-test.md
[previous]: base-protected-names.md
[isolated]: base-isolated-cell.md
