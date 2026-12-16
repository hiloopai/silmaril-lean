# Reusing an atomic proof at 1e57f9a6

[Neel Krishnaswami][credit] revised the rule for allocating a shared
location in *ssa-v2* at `1e57f9a6d08ccf249e943f48566cb0243248574f`.
**Every [bed92cca triple](../krishnaswami-cas.md) still works.**
Use Silmaril’s [`Protocols.ATriple.of_fixed`][compat] to keep the same
tree, precondition, initial names and return post. Use
[`AtomicMigration.rebase`][api] to change the initial names.
Some new triples have no old proof. This page explains why and what the
[Protocols import](../krishnaswami-protocols.md) tells you about a run.

## What changed at allocation?

Read `notes/concurrent/ra/cas.md` §§3.4 and 5.1. A protocol family
`Q` assigns a resource assertion to each possible cell value. Let
`D` be the known names, `l` the fresh location and `t` its positive
initial timestamp.

| The safety obligation | bed92cca | 1e57f9a6 |
| --- | --- | --- |
| Choose the family and the resource to deposit | Once, before considering any `l, t`. Require `supp Q ⊆ D`. | For each `l, t`, choose a family and split the owned part. |
| Names available to the continuation | `insert l D` | `insert l (D ∪ supp Q)` |
| What stays the same | Each value’s assertion is precise. | The same precision condition, allocated value, machine step and full token. |

The triple for a **fixed** family drops the premise that its names are
already known. It still needs a view-monotone interpretation, precision
at every value and known support of the initial value.

Silmaril’s `Protocols.allocAtHolds.of_fixed` uses the historical
choice at every location. Since the old support is contained in
`D`, the two continuation sets are equal. `Protocols.ASafe.of_fixed`
applies this argument coinductively, preserving both knowledge-indexed
posts even through thread and loop nodes. This direction requires no
new law of the interpretation.

Krishnaswami’s `Protocols.ASafe.forget_names` does more. For
equivariant formula interpretation and family application, it removes
extra initial names if the remaining names support the tree, view,
owned part and both knowledge-independent posts. On return or stop,
the names of the resulting part are known.

**To shrink or replace the initial name set**, first use the old
triple with both sets of names available. Then forget the old set.
Silmaril’s `at_input` does this for one view and owned part. For
`rebase`, the new set must support the code and the return assertion.
At each view, the new set together with the view’s support must
cover the names of every part admitted by the precondition.
Both results use the two equivariance premises above.

## Why the converse fails

In the [example model][defs] every family is an address. Each formula
requires exactly the empty resource. The interpretation is precise,
monotone in the view and respects renaming. No family has empty
support. The program allocates a shared zero and returns the location.

Under the old rule, even with an unrestricted post one must already
know **some** address. Under the new rule, the initial set can be
empty. `new_triple` uses `rebase` on an old proof with one known name.
`old_safe_iff` gives the same test at zero view with no owned
resources. `forget_differs` checks Krishnaswami’s clause-level
obstruction directly against `XCl.Forget`. The difference is in the
safety proof. It requires no change to the machine or its fresh choices.

Here `meaning 0` denotes the empty-resource assertion for every view.
Build with `lake build --wfail +Silmaril.SSA.AtomicMigration.Thms`.
Save the example as `Client.lean` and run `lake env lean Client.lean`.

```lean
module
import Silmaril.SSA.AtomicMigration.Thms

open SSA SSA.SepAlg SSA.RAV SSA.RAV.Atomic SSA.AtomicMigration
open scoped SSA.ProdAlg

example :
    Protocols.ATriple meaning family ∅ (meaning 0) (allocate ℕ) (fun _ _ => Set.univ) ∧
    ¬ ATriple meaning family ∅ (meaning 0) (allocate ℕ) (fun _ _ => Set.univ) :=
  ⟨new_triple ∅, fun h => Finset.not_nonempty_empty ((old_triple_iff ∅).mp h)⟩

example {X : Type} [Nom.Nominal ℕ X] {D : Finset ℕ}
    {P : VAssn ℕ ℕ ℕ} {B : X → VAssn ℕ ℕ ℕ}
    {c : Tree (thrSigF ℕ ℕ (Atomic.asig ℕ)).R X}
    (h : ATriple meaning family D P c B) : Protocols.ATriple meaning family D P c B :=
  Protocols.ATriple.of_fixed h
```

## What follows for a returning pool?

In `ra/cas.md` §§4.3 and 7.5, `aSafe_exits` starts with the
[closed-pool hypotheses](dec16-latest.md#from-a-triple-to-a-run)
and an actual returning run. It gives a representative of the
**same result, main view and memory modulo private names**. At some
extended set of known names there is a part satisfying the return
post with that result and view. The conclusion gives no resource
split of the final memory and no promise that a run returns.

The exchange lock client and the two-child `flipAt` client have
no fault and every return is a bit. Numbers are unchanged by
renaming, so these bounds apply to the literal reply. They give
no guarantee that both replies occur, or that every schedule
terminates. The CAS lock loop and counter are still separate
examples on paper **at this revision**.

## Other changes in the notes

| Source | Result and boundary |
| --- | --- |
| `concurrent/bridge.md` §§2.1–3 | B1b,c and the morphisms now have [Lean proofs and clients](../krishnaswami-protocols.md). A map preserving iteration carries λ_lab interpretations forward. B5, interpreting the whole calculus over nominal sets, is still a proposal. See also Silmaril’s separate [transport of typed Hoare judgments](../../hoare-transport.md). |
| `concurrent/signature-proposal.md` §1.7 and `safety.md` | B0 unifies extension by extra operations. The split between interpretation and machine, general transport of annotated judgments and atomic syntactic soundness are separate tasks. The assertion lemmas move from `Std/Assn` to `Conc/AssnLaws`. |
| `lab-assertions-fork.md` §9, decisions 60–63 | The design calls for one equality that observes deadlock. This does not change the proved segment rules or add stuck states to the existing scheduler outcomes. The [N5 example](join-invariant.md) still applies to whole-unit read-only invariance. |
| Original base rules | The three base assertion notes and `Ref/{Sound,Replace}` are unchanged. The [five-contract S2 and theory §1.9 questions](dec16-latest.md#what-stays-open-in-the-base-calculus) concern derivability. Neither a more permissive atomic allocation clause nor a semantic transport theorem supplies it. |

There are 44 notes and 682 Lean topics at this revision. The
15 commits since `bed92cca` add 13 topics and rename one. Nine
notes change. See the [source hashes and public headers](../delta-protocols.tsv)
and the [earlier comparison](dec16-latest.md) for claims at the
previous pin.

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[compat]: ../../../../Silmaril/SSA/KrishnaswamiProtocols/Compatibility/Allocation/Thms.lean
[api]: ../../../../Silmaril/SSA/AtomicMigration/Thms.lean
[defs]: ../../../../Silmaril/SSA/AtomicMigration/Defs.lean
