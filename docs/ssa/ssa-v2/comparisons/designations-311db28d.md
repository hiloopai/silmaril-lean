# Moving an SSA equation to another signature

**Compute the target designation with `Designations.image h D`.**
When both erased signatures use the four choice laws, the underlying
signature map `h` lifts exactly when this image equals the target
designation. The lift is unique. Use it to [transport an erased equation](#public-client)
without repeating the induction on its derivation.

[Neel Krishnaswami][credit] splits the designation in *ssa-v2*,
`notes/concurrent/signature-proposal.md` §1.7, B3′. The
[independent API][api] uses his earlier four-field public record.
The criterion applies to both presentations.

## What has to match?

| Field of the earlier `S.Des` | Parameter in B3′ | Image under `h : Sig.Hom S T` |
| --- | --- | --- |
| `flip`, `loc` | `D : S.Des` for the interpretation and the model | `⟨h.flip D.flip, h.base D.loc⟩` |
| `tid`, `lck` | `N : S.ThrDes` for the thread model and erased terms | `h.thr N`, the two sorts mapped by `h.base` |

The choice operation has type `1 → 1 + 1`. Its argument and result
type proofs are determined by the operation. Neither pair of fields
contains the other. In B3′, `Ref.Model A D W` needs no thread sorts.
`ThrModel I N` supplies the interpretations of thread and lock names.
The erased term type `ETm N Γ L K` needs no model. `ESig.ofDes S D N`
uses both designations. On the earlier [public interface][sig], use
`ESig.ofDes S D` with all four fields.

- `image_id` and `image_comp` let you compute the target in stages.
- `target` is necessary for **any** erased axiom tables. `unique`
  says that for fixed signatures there is at most one lift of a given map.
- `lift_iff` gives sufficiency for the four choice laws. Krishnaswami
  proves that each maps to a choice law. For arbitrary axiom tables
  you must also prove `ESig.Hom.ax` for each source axiom.

This test is for a morphism. Failure does not rule out deriving a
particular target equation some other way. It gives no transfer of
an annotated typing, effect, machine behavior or resource contract.

## Public client

The first example applies Krishnaswami’s equation transport theorem X5.
The second rejects a target with the wrong lock sort. Save as `Client.lean`.

```lean
module

import Silmaril.SSA.Designations.Thms

open SSA

variable {S T : Sig} (h : Sig.Hom S T) (D : S.Des)

example {Γ : Ctx S} {L : S.LTy} {K : S.CTy}
    {e f : (ESig.ofDes S D).Tm Γ L K} (eq : (ESig.ofDes S D).Eqv e f) :
    (ESig.ofDes T (Designations.image h D)).Eqv
      ((Designations.lift h D).map e) ((Designations.lift h D).map f) :=
  (Designations.lift h D).eqv eq

example (D' : T.Des) (wrong : h.base D.lck ≠ D'.lck) :
    ¬ ∃ g : ESig.Hom (ESig.ofDes S D) (ESig.ofDes T D'), g.toHom = h := by
  intro found
  exact wrong (congrArg Sig.Des.lck ((Designations.lift_iff h D D').mp found))

#print axioms Designations.lift_iff
#print axioms Designations.unique
```

```sh
m=Silmaril.SSA.Designations.Thms
lake build --wfail +$m
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$m"
```

## What changed for concurrent programs?

The following results are already in Krishnaswami’s
`1df3cb17934d33043540b19d20eeca6dc938c1b3`, before B3′.
The names in the middle column refer to that source. The links on
the right give independently usable public APIs.

| Source claim | Result and premises | Related Silmaril proofs |
| --- | --- | --- |
| J9, K1–K2 | `scRuns` validates ordinary operations, their empty-transfer lifts, observation, fork, six synchronization clauses and the partial structural laws. | [Operations and observation](interpreted-actions-2920f0f3.md) and [synchronization](synchronization-899e2461.md) give nine clauses by sequencing. |
| K3 | `scRunsSafety` uses validity on runs in partial mode and the existing total SC safety relation in total mode. | [Typed triples](run-validity-bridge.md), [what the stop post must guarantee](stop-transfer.md) |
| R0–R2 | `LeRet.bind_left` needs validity of both composites. `LeR.bind_right` and `LeR.node` use threadwise safety of the prefix and growing posts. Both sides are compared for joint deadlock as well as the four earlier observations. | [Order and post transfer](run-order-d5ca7124.md), [sequencing and loops](context-order.md), [join exchange and all seven detach laws](handle-order.md) |
| Atomic stages | `machW_restrict_liftHom` transports outcomes, faults and exits with views for supported trees whose ghost families come from heaps. View growth and unique splitting under erasure are proved. | [Guarded observation and heap slices](mixed-safety.md), [closed non-atomic SC-to-RA transfer](closed-over.md) |

**Two routes to a run triple.** K3 assumes equivariance, no invention,
local actions, W1, valid contracts and the specified effect generators.
Exclude the two equation-to-effect rules at the inner flag. Then
`CDerOn.reg_validRuns` and `lab_validRuns` apply directly if neither
flag enables `roInv`. For a typed partial region that uses `roInv`,
apply `CDerOn.valid` followed by `scPart_validAt_runs` to the safety
component. This keeps the effect and uses annotated SC safety.

For the annotated step use the [Guarded release](../krishnaswami-guarded.md).
Its `Conc.Rules.Thms`, `Conc.MetaRules.Thms` and `Conc.Sound.Thms`
under `Silmaril.SSA.KrishnaswamiGuarded` expose `SSA.Guarded.Ref.CDer`,
`CDerOn`, `CDerOn.soundIn`, `CDerOn.valid` and `CDer.valid`.
The rule enumeration remains `SSA.Ref.CRuleD16`. That release precedes K3.

A direct proof for an **arbitrary** run triple still needs
`(scRuns T).RoInv Es` from the segment effect in `CEffReg`.
[Whole-pool read-only behavior][ro] is a different premise.
[N5 and N7](../krishnaswami-runs.md) rule out unrestricted recovery of
threadwise safety from runs. Semantic subsumption along `LeRet` is
available with W1. It adds no equation or subsumption rule to the calculus.

**B4b remains a proposal.** [B4a](../krishnaswami-syntax.md) identifies
the ordinary operation clause with the special case that takes and
returns no transferred resources. B3′ changes the indices. The notes
outline changing the operation, congruence and context rules for
nonempty transfers. Neither step proves a generic typing rule for
arbitrary [compare-and-swap protocols](cas-use-23870e57.md).

## Revision boundary

The comparison ends at `311db28ddf11fee11b2e8cc2f9234134fc68839f`.
B3′ at `c729ccfaccd36f9ecb1d108e24c2f3fc93bc5303` edits 175 Lean
files. The next commit changes only the B4b plan in the notes.
Both use Lean tree `019ae7790a1a00ae171e952282940f9090e1b80b`.
The final notes tree is `d37276dafa547b927dd8320965a0698e83bff08f`.
See [current coverage](../current.md) for released imports. The original
five-contract S2 and §1.9 record equations are unchanged.

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/Designations/Thms.lean
[sig]: ../../../../Silmaril/SSA/KrishnaswamiBridge/Sig/EEqv/Thms.lean
[ro]: ../../../../Silmaril/SSA/Refinement/RunValidityBridge/Posts.lean
