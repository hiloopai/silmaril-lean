# Neel Krishnaswami’s two orders on pools

Use **`SSA.PoolOrders.SC.PoolEqAt` for equality on runs**, including possible
stuckness. Use `PoolEqAtS` for the four-clause test. These spellings implement
decision (a) of *ssa-v2*, `notes/concurrent/refinement.md` §4.14 at
`a441ece4e35d27052668bcae6e5d6c80b7911760`. The [change of semantics](krishnaswami-run-order.md)
preceded the change of names.

**Neel Krishnaswami** wrote the calculus, proofs and both naming revisions
in `notes/concurrent/signature-proposal.md` §1.7. Silmaril supplies the
[header](../../../Silmaril/SSA/KrishnaswamiPoolOrders/Thms.lean), aliases and
[client](../../../tests/ssa/krishnaswami/PoolOrders.lean) with his permission.
See the [notice](../../../NOTICES/KrishnaswamiSSA/README.md) for the original
`80df7eaef18731316a51ccf036a32b6eb662b033` pin and third-party credits.

For the subsequent [effect rules on runs](run-effects.md), including
whole and shared acquisition, use `SSA.RunEffects`.

## Choose an order

The names below are relative to `SSA.PoolOrders`. The [shared header](../../../Silmaril/SSA/KrishnaswamiPoolOrders/Compatibility/Orders/Thms.lean)
is available through either the [SC](../../../Silmaril/SSA/KrishnaswamiPoolOrders/SC/Thms.lean)
or [RA](../../../Silmaril/SSA/KrishnaswamiPoolOrders/RA/Thms.lean) import.

| What is compared | On runs | Four clauses |
| --- | --- | --- |
| Pools and region denotations | `SC.PoolRel`, `SC.PoolEqAt`, `SC.PoolLeAt` | `SC.PoolRelS`, `SC.PoolEqAtS`, `SC.PoolLeAtS` |
| Semantic equality | `SC.EqSem.pool` | `SC.EqSem.poolS` |
| Thread and read-only laws | `Ref.PoolThreadLaws`, `Ref.PoolRoLaws` | `Ref.PoolThreadLawsS`, `Ref.PoolRoLawsS` |
| Consequence of a standard equation | `SC.Std.CEq.poolEqAt_std` | `SC.Std.CEq.poolEqAtS_std` |
| Underlying SC equality of an RA overlay | `Ref.eqPool` | `Ref.eqPoolS` |

`SC.PoolRel.poolRelS`, `SC.PoolEqAt.poolEqAtS` and
`SC.PoolLeAt.poolLeAtS` forget the extra observation. The converse fails
even when both endpoints are valid. At half a lock, acquire then release
can get stuck if the environment holds the lock. An immediate exit cannot.

```lean
module
import Silmaril.SSA.KrishnaswamiPoolOrders.SC.Thms

open SSA.PoolOrders
open SSA.Designated.SC.Std (n1L n1R n1Pre)

example : SC.PoolLeAtS (n1L (𝔸 := ℕ)) n1R n1Pre ∧
    ¬ SC.PoolLeAt (n1L (𝔸 := ℕ)) n1R n1Pre := by
  obtain ⟨hl, hr, hs⟩ := SSA.Designated.SC.Std.ceqReg_poolEq_le_iff.mp (SC.Std.n1_le (𝔸 := ℕ))
  exact ⟨hs, fun h => SC.Std.n1_not_leR (SC.Std.ceqReg_poolEq_le_iff.mpr ⟨hl, hr, h⟩)⟩
```

## Hypotheses that survive the rename

- `SC.Std.poolEq` is still `SSA.RunOrder.SC.Std.poolEq`. Both current
  thread-law records have fourteen fields. The fifteen-law table and
  the two-lock counterexample remain available through the
  [historical adapters](krishnaswami-run-order.md#reusing-earlier-proofs).
- `Ref.sat_ofPool` proves `SatRun` for the revised table. It requires
  equivariance, no invention, W1, locality, no action returning `some ∅`,
  axioms equal on runs at valid endpoints, and the thread laws.
  `SC.Std.sat_poolEq_proved` discharges these conditions at the standard heap.
  Outer soundness still asks for determinacy or uniformity when the respective
  rule is enabled.
- `Ref.CDerOn.ctxEq_thr_ra` uses the run hypotheses at the SC machine and
  concludes equality of ordinary contextual outputs on the RA machine.
  It assumes valid specifications, valid action effects, nonempty formulas,
  axioms equal at a type on valid endpoints and the outer rule conditions.
  The `_of_sat` form takes conditional satisfaction in place of nonblocking.
  §4.14(e) retains stage 1 endpoint and context safety. RA stuckness
  preservation and unrestricted uniformity do not follow from this rename.

## Migrate by name

1. [B7 group 3](delta-pool-orders.tsv), `40205948d21147ae5b2b42aff969102051e0c930`,
   follows the [atomic erasure release](krishnaswami-atomic-erasure.md).
   The [244-name table](pool-orders-names.tsv) gives the new source name,
   its existing public implementation, the old source name and the source
   module. For the new spelling replace the leading `SSA.` by
   `SSA.PoolOrders.`. The listed leaf header still exports the implementation.
   Unchanged declarations keep their earlier imports. In particular `LeR`,
   `EquivR`, `CtxEqR` and `n1_not_leR` retain the `R`.
2. [B7 group 2](delta-spec-family.tsv), `4173ea21042244647d00d42c434f76529d35dc65`,
   calls the generic family `𝒪 : OpSpecs T` and reserves `Sg` for `Specs`.
   The public derivations keep their existing binder names. Pass the family
   positionally or write `(Sg := 𝒪)` in place of the new source’s
   `(𝒪 := 𝒪)`. In `lean/SSA/Generic/Calculus/Conc/OpLift.lean` the family
   is `Sg.lift`. In `lean/SSA/RA/Atomic/StageExample.lean` it is `aSpecs`.
   The client uses the lifted heap specifications to derive an equation
   returning 7 and checks law satisfaction under an RA overlay.

## Reproduce the public checks

The comparison with the earlier stock Lean build checks all 802 imports and
the types and available bodies of 34,340 constants, including 21,074 theorem
proofs, modulo the rename, binder names and expression metadata. Comparing
the stock build with Silmaril checks 20,431 public types and 3,033 non-proof
values up to renaming and definitional equality. Kernel replay checks the
ported proofs independently. The client resolves all 244 spellings and checks
their signatures. Only `propext`, `Classical.choice` and `Quot.sound` are
allowed in the transitive audit.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiPoolOrders.Thms'
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiPoolOrders.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/PoolOrders.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 811 \
  KrishnaswamiPoolOrders KrishnaswamiAtomicErasure KrishnaswamiRunOrder KrishnaswamiInterpErasure KrishnaswamiPoolLawsR KrishnaswamiPoolContexts KrishnaswamiRunTriples KrishnaswamiStageSound KrishnaswamiStageClauses KrishnaswamiStageOps \
  KrishnaswamiOpSpecs KrishnaswamiErasure KrishnaswamiDesignations KrishnaswamiRunSafety \
  KrishnaswamiGuarded KrishnaswamiSyntax KrishnaswamiPoolLaws KrishnaswamiRuns \
  KrishnaswamiValidity KrishnaswamiBridge KrishnaswamiMessage KrishnaswamiCASUse \
  KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked \
  Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 \
  KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
```
