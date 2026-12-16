# Neel Krishnaswami’s CAS counter and lock at 23870e57

**Neel Krishnaswami** wrote *ssa-v2* and the proofs in this addendum.
Silmaril publishes them with his permission. The [notice](../../../NOTICES/KrishnaswamiSSA/README.md)
credits the underlying work and records the original pin
`80df7eaef18731316a51ccf036a32b6eb662b033`.

At `23870e57b5cdd0dd9ca090d0188d955921877f3e` (16 December 2026),
two closed programs use compare-and-swap (CAS). Neither can fault on the
release/acquire machine. **If the program exits**, the counter returns a
natural number and the lock program returns 0 or 1.

Import [`Silmaril.SSA.KrishnaswamiCASUse.Thms`](../../../Silmaril/SSA/KrishnaswamiCASUse/Thms.lean)
for all 686 source topics. The [Protocols release at `1e57f9a6`](krishnaswami-protocols.md)
retains its earlier, lock-only instance. The abstract programs and rules
below live in `SSA.RAV.Atomic`. Qualify the new concrete model with
`CASUse` to use both models in one file.

## What happens on a failed CAS?

In the [CAS rule](../../../Silmaril/SSA/KrishnaswamiProtocols/RA/Atomic/Rules/Thms.lean),
`Sum.inl y` reports a mismatch with the expected value and `Sum.inr ()`
reports success. Both loops start by expecting 0. Their continuations
use the opposite tags for iteration, with `inl` for return and `inr` for retry.

| Program | On mismatch | On success |
| --- | --- | --- |
| [`incr`](../../../Silmaril/SSA/KrishnaswamiCASUse/RA/Atomic/Counter/Defs.lean) | Retain the token and resource `J`. Retry with the observed number `y` as the next expected value. | Write the successor, transfer `J` into the shared resource and return the number replaced. |
| [`lockAtCas`](../../../Silmaril/SSA/KrishnaswamiCASUse/RA/Atomic/LockCas/Defs.lean) | Retain the token. Retry with expected value 0. | Change 0 to 1 and obtain the protected resource `J` alongside the token. |

## From loop triples to pool exits

The source paths below are relative to `lean/SSA/RA/Atomic/`. See
`notes/concurrent/ra/cas.md` §§7.1, 7.3–7.5. Both loop triples use
`Protocols.ATriple.cas` and `dagger`. They require nominal families
and formulas, a meaning monotone in the view, and the location in the
known-name set. The precondition supplies a token of share `q`.

| Source | Hypotheses and checked result |
| --- | --- |
| [Counter.lean](../../../Silmaril/SSA/KrishnaswamiCASUse/RA/Atomic/Counter/Thms.lean) | `CounterFam.incr` needs monotone `J`, satisfiability of `Q(x)` only at numbers, and `J ∗ Q(n) ⊆ Q(n+1)` at every view. It takes one `J` and returns a number with the token. `CounterFam.counterUse_triple` allocates at 0 and increments twice in sequence. It needs precision of every `Q(u)` and starts from `Q(0) ∗ (J ∗ J)`. |
| [LockCas.lean](../../../Silmaril/SSA/KrishnaswamiCASUse/RA/Atomic/LockCas/Thms.lean) | `LockFam.lockCas` uses `Q(0) = J`, `Q(1) = emp` and impossibility at all other values. It gives the same resource postcondition as acquisition by exchange. |
| [LockCasUse.lean](../../../Silmaril/SSA/KrishnaswamiCASUse/RA/Atomic/LockCasUse/Thms.lean) | `FlipSem.lockCasUse_triple` allocates a bit cell and a lock, acquires by CAS, reads once and releases by [exchange](../../../Silmaril/SSA/KrishnaswamiCAS/RA/Atomic/Lock/Defs.lean). The proof uses exclusivity of the bit cell at release. |
| [Inst.lean](../../../Silmaril/SSA/KrishnaswamiCASUse/RA/Atomic/Inst/Thms.lean) | `CASUse.iapp` and `isem` interpret the expanded families and formulas. `isem_precise_star` combines two precise formulas. `closed_exits` yields the postcondition at a representative of the nominal result. `num_of_res` transfers the same number to the observed exit. |
| [InstCounter.lean](../../../Silmaril/SSA/KrishnaswamiCASUse/RA/Atomic/InstCounter/Thms.lean) | `CASUse.counterFam` takes `J = emp`, and `counter_precise` proves precision. `counterUse_not_faults`, `counterUse_exits_nat`, `lockCasUse_not_faults` and `lockCasUse_exits_bit` hold from any initial memory and view, over infinite names with decidable equality. |

These results concern partial correctness after `Tree.forget`. They give
no termination, fairness, exact count or final heap guarantee. The two
increments are in one thread. The [message family](../../../Silmaril/SSA/KrishnaswamiCASUse/RA/Atomic/Inst/Part1/Thms.lean)
maps 1 to ownership of a cell containing 37 and all other values to
`emp`. This cut includes its interpretation but no closed message-passing
program theorem for §7.4. The separate [message-passing proof at
`a2ebf544`](krishnaswami-message.md) establishes the exact result 37 on exit.

## Public client

```lean
module

import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.InstCounter.Thms

open SSA RAV RAV.Atomic

example (m : Mem ℕ) (V : RA.View ℕ) :
    ¬ RPoolFaults (Atomic.mach ℕ)
      (St.init (Tree.forget (counterUse (𝔸 := ℕ) (CASUse.IFml ℕ))), Views.init V) m :=
  CASUse.counterUse_not_faults m V
```

The [Silmaril clients](../../../tests/ssa/krishnaswami/CASUse.lean)
check both branches, instantiate both triples with half tokens, use
both models and exclude a name as the counter result and 2 as the
lock result.

## Revision and checks

Two commits follow `1e57f9a6d08ccf249e943f48566cb0243248574f`.
The Git trees are `15c6e1290f485ef84b757ab424ad0b77302b1b0a` for
`lean/` and `7cf196c37679d4e3b32e710cf8ada8ab532354f0` for `notes/`.

- Apply [delta-cas-use.tsv](delta-cas-use.tsv) after the
  [Protocols tables](krishnaswami-protocols.md#revision-and-name-tables).
  It lists four new topics, the changed instance and umbrella, and two notes.
- Overlay [cas-use-names.tsv](cas-use-names.tsv) and apply the longest
  matching component prefix once. There are 60 new source names and 35
  earlier names with new targets. The generic `ptsTo_smul` and `atTok_smul`
  proofs are shared. Silmaril adapted imports, namespaces and the proof
  layout for its [Lean toolchain](../../../lean-toolchain).

```sh
lake build --wfail +Silmaril.SSA.KrishnaswamiCASUse.Thms
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiCASUse.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/CASUse.lean
lake env lean -DwarningAsError=true -DautoImplicit=false --run tests/ssa/krishnaswami/ClosureAudit.lean 696 \
  KrishnaswamiCASUse KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked \
  Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 KrishnaswamiRevised \
  KrishnaswamiExtensions Krishnaswami
node tests/ssa/krishnaswami/check_docs.cjs
```

The [audit](../../../tests/ssa/krishnaswami/ClosureAudit.lean) includes
ten historical topics and private proof dependencies. Only `propext`,
`Classical.choice` and `Quot.sound` occur. Comparison with the Lean 4.34.0
build matched 18,908 public source-associated types, including 11,473
explicit theorems, and 2,800 definition values. After name translation,
915 types and 299 values needed a destination kernel check of definitional
equality. The rest matched structurally. The comparison excludes proof-term
identity, private names and compiler-generated helper equivalence.
