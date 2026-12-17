# Release/acquire under signature restriction

**Neel Krishnaswami** designed the semantics and proved the injective
relabelling theorems in *ssa-v2*. See [credits and pins][notice],
`notes/concurrent/model.md` §5.14, `theorems.md` §6.6 (X0–X4) and
`signature-proposal.md` §§1.4–1.5 (TR2–TR3), as of the
[run-order release](../krishnaswami-run-order.md). These new Silmaril
proofs extend [his RA pool comparison][prior] to **contractions**, where
different opcodes or argument values have the same image.

**A viewed machine and its restriction give the same RA results.**
Compare the same initial memory and views in both languages. The
target is free to have operations absent from the source. Replies
must map bijectively, as they do for the
[designated signature maps](signature-restriction.md). This neither
identifies SC outputs with RA outputs nor constructs an SC overlay
for atomic accesses.

## What transfers

Import [`Silmaril.SSA.SignatureRestriction.RA.Thms`][api].
Names below are in `SSA.SignatureRestriction.Viewed`.

| Interface | Claim and hypotheses |
| --- | --- |
| [`overlay`][over], [`restricted`][typed] | Given an `Over`, restrict both machines. Keep erasure, the lifts, resource splits and currency. Prove locality, step erasure, lifting, frame preservation and the bounds on names. `restricted` puts this overlay over the designated thread machine from X2. |
| [`step_back_iff`][step] | A fixed target step from related pools lifts with its exact atoms, views and memory iff its new atoms avoid the original pool's support. The forward direction is Krishnaswami's `PRelab.step_right`. |
| [`scheduled`][runs] | For an equivariant viewed machine and `PRelab` pools, all bound exits including final view, faults, divergence and possible deadlocks agree separately. No safety, (I0), empty-pool or overlay premise. |
| [`Agrees.out`, `.triple`, `.total`][outputs] | Ordinary `outR` and both framed triples agree. The postcondition can depend on the final view. It needs no equivariance hypothesis. |
| [`safe_iff`, `safeX_iff`][safe], [`stage_iff`, `total_iff`][total] | Source safety at a fixed view and part is image safety **and** support of the source root by the known atoms. Levels, locksets, obligations and ordinal stages are unchanged. Only `safeX_iff` needs the reply condition below. |
| [`scheduled_reg`, `scheduled_lab`, `judgment_safe_iff`][terms] | X0 identifies the source and image exit carriers. Typed terms supply finite support. The scheduler theorems accept any equivariant viewed machine. The judgment theorem tests the partial and total typing clauses of a given overlay. |
| [`overlay_comp`, `clauses_comp`][comp], [`restrict_comp`, `Agrees.trans`][outputs] | Restricting twice gives the same overlay and clause family as the composite. Identity acts trivially. Together with [`relabel_comp`][trees] these compare the same action trees and machines along either path. |

## Where names matter

A contraction can erase a dependency on an atom. The target may then
allocate that atom even while the original pool still uses it. For
whole runs, Krishnaswami's fresh-step and exit-chain lemmas let the
reverse simulation avoid the current source support. It preserves
the class of `(result, main view, memory)` under binding of private
names. This is precisely the equality used by `RPoolTripleV`. The
same fresh representative works for the original frame. For literal
equality of exit representatives, use the earlier injective theorem.

Ordinary safety adds the names of each reply to the known set. For
custom `XFam` clauses, [`RecordsReply`][reply] suffices at target
opcodes in the image. It says the clause can also promise that the
reply's names belong to the next known set. Atom-free replies satisfy
it automatically. `recordsReply_comap` preserves it along further
restrictions. Arbitrary extra clauses are not assumed to satisfy it.
The earlier [injective theorem][extra] needs no such test.

## Public example

The [client][client] identifies two base sorts and two choice
instructions in the standard RA heap. Both instructions return the
reply. It proves validity for the restricted overlay, equal outputs
from all views and memories, and equivalence of their total triples
for every precondition and postcondition.

```lean
module
import Silmaril.SSA.SignatureRestriction.RA.Thms
import Silmaril.SSA.SignatureRestriction.Example.Thms

open SSA SSA.Designated.Ref SSA.SignatureRestriction SSA.SignatureRestriction.Coins
open scoped SSA.ProdAlg

local notation "p" => restriction (B := baseDes) merge heap rfl rfl

example : RValidReg (Viewed.restricted p (RAV.overT ℕ)) exits
    (fun γ => (coin false).den γ) (fun γ => (.emp : CAssn thr []).sat γ) :=
  (rValidReg_iff _).mpr coin_valid
```

```sh
make check CHECK_TARGETS=+Silmaril.SSA.SignatureRestriction.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/signature-restriction/RA.lean
lake env lean -DwarningAsError=true tests/ssa/signature-restriction/Audit.lean
lake env leanchecker --fresh Silmaril.SSA.SignatureRestriction.Thms
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[prior]: ../../../../Silmaril/SSA/KrishnaswamiRuns/RA/RelabelPool/Thms.lean
[extra]: ../../../../Silmaril/SSA/KrishnaswamiGuarded/RA/Atomic/RelabelX/Thms.lean
[client]: ../../../../tests/ssa/signature-restriction/RA.lean
[trees]: ../../../../Silmaril/SSA/SignatureRestriction/Institution/Thms.lean
[api]: ../../../../Silmaril/SSA/SignatureRestriction/RA/Thms.lean
[over]: ../../../../Silmaril/SSA/SignatureRestriction/RA/Overlay/Thms.lean
[step]: ../../../../Silmaril/SSA/SignatureRestriction/RA/Step/Thms.lean
[runs]: ../../../../Silmaril/SSA/SignatureRestriction/RA/Runs/Thms.lean
[outputs]: ../../../../Silmaril/SSA/SignatureRestriction/RA/Consequences/Thms.lean
[safe]: ../../../../Silmaril/SSA/SignatureRestriction/RA/Safety/Thms.lean
[reply]: ../../../../Silmaril/SSA/SignatureRestriction/RA/Safety/Defs.lean
[total]: ../../../../Silmaril/SSA/SignatureRestriction/RA/Total/Thms.lean
[typed]: ../../../../Silmaril/SSA/SignatureRestriction/RA/Typed/Defs.lean
[terms]: ../../../../Silmaril/SSA/SignatureRestriction/RA/Typed/Thms.lean
[comp]: ../../../../Silmaril/SSA/SignatureRestriction/RA/Composition/Thms.lean
