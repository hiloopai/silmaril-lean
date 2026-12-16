# Resource ownership and run validity at 5f29657e

Two results about **Neel Krishnaswami’s** *ssa-v2* depend on what
each thread owns. In the concrete CAS counter model, every formula
whose meaning differs from `emp` has a finite bound on simultaneous
copies. In the proposed example separating sequential consistency (SC)
from release-acquire (RA), the parent reads a cell it gave away.
That program already violates SC run validity.

These are independent Silmaril proofs about the notes at
`5f29657e4c03b9bd407e591ba9a912bad3c82c35`.
The [Bridge](../krishnaswami-bridge.md) and
[Validity](../krishnaswami-validity.md) releases supply the unchanged
interpretation and run predicate respectively.
See the [attribution notice](../../../../NOTICES/KrishnaswamiSSA/README.md).

## How many counter units fit?

In `notes/concurrent/ra/cas.md` §7.5, a counter holding one unit of
resource `J` per increment needs the separating product of `n` copies
at count `n`. Use [`SSA.CASCapacity`][cap] for
`SSA.RAV.Atomic.Counting.IFml` and its interpretation `isem`.

| Question | Answer |
| --- | --- |
| When is the number of copies bounded? | `bounded_iff` tests whether the meaning of `J` differs from the singleton empty part at **one** view. The bound applies at **every** view. It also covers impossible formulas. No precision premise is needed. |
| Does syntactic inequality suffice? | No. `empty_product` exhibits `emp ∗ emp`. Every separating power still denotes `emp`. |
| How big can a token product be? | Zero copies always fit. For `n > 0`, `copies_token` identifies the **whole set of parts** with that for a single share of size `n·q`. By `token_iff` it is inhabited exactly when `q > 0` and `n·q ≤ 1`. |
| What about compound units? | `copies_star` regroups the product by factor. Two exclusive histories at the same key cannot compose. Any bounded factor thus bounds the whole. |

The six constructors are `emp`, false, a bit cell, a points-to cell,
an atomic token and separating conjunction. The bound concerns one
fixed formula in this language. It imposes no bound on machine
integers, retry counts or a family that changes the resource key
with each increment. See also [what the counter triple promises](cas-use-23870e57.md).

## Why the read before join fails

In `notes/concurrent/ra/later.md` §8 the child writes 1. The parent
reads the same address, discards the value and joins. Both fork
annotations are `y ↦ −`. The proposed separation requires this
program to satisfy the SC triple on runs from `y ↦ 0`.

1. Start with the idle observer, an empty table and no main stop token.
   Fork transfers the singleton heap to the child.
2. The parent now owns a handle and an empty heap. Its next node is a
   read. With the empty frame that read is undefined.
3. This is a reachable `ThrFault.act`. The child has yet to take a step.
   A read could succeed on the whole heap, but `Pool.ValidRuns` tests
   the local fault in **every** reachable state.

In [`SSA.Refinement.ReadBeforeJoin`][early], `fork_fault` works for
any child tree. `not_valid` excludes every return post for the
written program with empty main stop post. `outside` excludes either
orientation of the [order on fault-free runs](no-fault.md), including
the suggested comparison with a parent that just joins. In
[N5](outbox.md) the parent joins **before** reading and gets the cell back.

This invalidates the proposed witness. The general implication from
SC run validity to RA fault freedom remains a separate question.
Step 1’s existing RA adequacy proofs use annotated safety. The
example supplies no justification for adding or ruling out
subsumption along the enlarged SC order in RA.

## What the six source commits prove

Since `6e048a653d77c3682827cb4f9676d39c2986063a`, nine Lean files
were added and twelve modified. Six of 45 notes changed, all in
`notes/concurrent/`. The following names describe **Krishnaswami’s
source** at this cut. The clients below need only the earlier imports.

| Note and claim | Evidence and limits |
| --- | --- |
| `refinement.md` §4.11, (T) | `SC/Thread/PoolTrich.lean` gives bottom, a local fault, waiting or a step. A fault can coexist with a step. For a defined action, [`fresh_outcome`](localoutcomes.md) already equates lack of a fresh representative with an empty set of outcomes, even without equivariance. I0 rules out that wait. |
| `invariant-safety.md` §§1, 4 and `lean.md`, H1–H4 | H1 tests the **live** stop at the current set of known names. H2 assumes both posts grow. `LeS.validRuns` uses W1, a growing stop post, and transfer of return membership between indices extending the initial set when the destination contains the pair’s support. `Env.take` observes the returned value and part. Annotated safety on the lower side supplies the fault and stop guarantees. [Monotonicity alone fails for returns](refinement-e62cbca4.md). |
| H4 and the negative examples | `SC/Thread/PoolValidEx.lean` and `SC/Std/ValidNotSafe.lean` give N5 and N7. N7 never returns. Silmaril also proves [N6 and N8](natural-order.md). In N8 a return gives 2, yet even the upper bound of 2 fails the annotated safety test for every replacement standard lock formula. |
| `refinement.md` §§4.11–12, O1 | From W1, a known fitting start and no reachable local fault, `Sound.of_known` gives fit, support of live trees and fault freedom throughout. The source proves split, resume-split, frame/unframe and P3 replacement. Framing excludes a live principal stop. P3 uses persistent, equivariant actions without invention of names and equivariant formulas. The first four observations need soundness below and support of the replacement. `replace_stuck` uses soundness of both whole pools. |
| `ra/cas.md` §5.3 and `ra/README.md`, TR2 | `RA/RelabelPool.lean` identifies outcomes for an injective signature map with bijective replies and exact agreement of the restricted machine. `RA/Atomic/RelabelRuns.lean` handles standard closed step-1 terms on `machG` and their erasures, in both modes. The typed results require `Std.specs`, `ActValid`, the initial heap assertion and exclusion of both `Rl false` equality-effect rules. |
| `ra/cas.md` §8.2 item 9 and `ra/later.md` §8 | The pool memory lacks the proof’s atomic cells. An observation requiring a cell can fault on erased memory. Heap-only families are a recommendation. The mixed safety instance and its world extension are separate from TR2. The local SC test above corrects the proposed RA witness. |

The source keeps the annotated domain of `LeS`. It proposes a
different domain, joint deadlock as a fifth observation and new rules
(O2–O4). For P5, distinguish a blocked action from **all** threads
being unable to step. For the P7/P9(a) tree bridge, an empty action
outcome can hide a blocked branch. The sketches assume I0. J0–J6
in `invariant-safety.md` §4 are a plan to compose triples on runs.
None of these proposals changes the earlier calculus or gives a
total subsumption rule.

## Try the two tests

From the repository root, build the two headers and save the Lean
block as `Client.lean`.

```sh
lake --wfail build +Silmaril.SSA.CASCapacity.Thms +Silmaril.SSA.Refinement.ReadBeforeJoin.Thms
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh Silmaril.SSA.CASCapacity.Thms
lake env leanchecker --fresh Silmaril.SSA.Refinement.ReadBeforeJoin.Thms
```

```lean
module
import Silmaril.SSA.CASCapacity.Thms
import Silmaril.SSA.Refinement.ReadBeforeJoin.Thms

open SSA RAV.Atomic.Counting
open scoped ProdAlg

example (k : ℕ) (V : RA.View ℕ) :
    (isem (CASCapacity.copies (.tok (1 / 4) k .counter) 4) V).Nonempty ∧
    ¬ (isem (CASCapacity.copies (.tok (1 / 4) k .counter) 5) V).Nonempty := by
  rw [CASCapacity.quarters, CASCapacity.quarters]
  omega

open Refinement Outbox.N5

-- Even allowing any return leaves the SC fault.
example (y : ℕ) :
    ¬ Pool.ValidRuns (Std.modelD16 ℕ).Mt Std.Fml.sem (fun _ => Set.univ)
      (fun _ => ∅) {y} (ReadBeforeJoin.program y) (part y (.num 0)) :=
  ReadBeforeJoin.not_valid y {y} _

#print axioms SSA.CASCapacity.bounded_iff
#print axioms SSA.Refinement.ReadBeforeJoin.not_valid
```

The source Git trees are `23fab7aca4d9adb9ac17ce2a01ddc5702823a85a`
for `lean/` and `f93208e2b2aafcb82b6af4d52fb225dd4ea4d0c2`
for `notes/`.

[cap]: ../../../../Silmaril/SSA/CASCapacity/Thms.lean
[early]: ../../../../Silmaril/SSA/Refinement/ReadBeforeJoin/Thms.lean
