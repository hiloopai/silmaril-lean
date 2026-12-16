# Neel Krishnaswami’s marked SSA calculus

Use [`Silmaril.SSA.KrishnaswamiMarked.Thms`](../../../Silmaril/SSA/KrishnaswamiMarked/Thms.lean)
for *ssa-v2* revision `97309f8c929aee0ccab39a114e09bae142cdadc1`
(16 December 2026). [Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)
wrote the calculus and its proofs. Silmaril publishes them with his
permission and supplies the names and clients below. The
[original import](ssa-krishnaswami.md) stays at
`80df7eaef18731316a51ccf036a32b6eb662b033`.

## Using the marked terms

The marking `ξ : Comp Γ` separates computational variables from ghost
variables. With `open SSA`, use `Marked.Ref.CTm` for terms with this
index, `Marked.Ref.CJudg` for judgments and `Marked.Ref.CDerOn` for
derivations with a selection of rules.

```lean
module
import Silmaril.SSA.KrishnaswamiMarked.Thms

open SSA

example {Γ : Ctx Marked.Std.sig} {ξ : Comp Γ} {L : Marked.Std.sig.LTy} :
    (Marked.Ref.CTm.stoup : Marked.Ref.CTm (Marked.Std.thr ℤ) Γ ξ L (.lab L)).er =
      ETm.stoup := rfl

example (g : Heap ℤ) :
    ¬ (Marked.Std.model ℤ).M.withSched.Blocked (Marked.Std.run2 (𝔸 := ℤ)) g :=
  (Marked.Std.prog2_runs g).2.2
```

This umbrella gives all 2,025 source declarations with a
`9BA` component suffix their source spellings under `SSA.Marked`.
It also exports shared parameters such as `Marked.Ref.CRule` and
`Marked.Std.model`. Common types such as `SSA.Ctx` and `SSA.ETm`
retain their names. Lean resolves each export to the existing constant.
Constructor patterns, reductions and earlier proofs therefore work
without conversions. Lean may display the historical name in messages
and printed types. Narrow topic imports still use the historical names.

| Source under `lean/SSA/` | Name with `open SSA` | Scope |
| --- | --- | --- |
| `Conc/Sound` | `Marked.Ref.CDerOn.soundIn` | Generic safety for typings uses the model and enabled rule laws. Equation validity depends on transfer to sequential consistency. |
| `Conc/ErasePool` | `Marked.Ref.CDerOn.out_er_noEqEffect` | Disabling both inner equation-to-effect rules avoids the axiom agreement premise for erasure of typed regions. |
| `RA/Adequacy` | `Marked.RAV.ctxEq_thr_std` | The standard thread equation implies contextual equality with erased observations. Determinacy and fix-uniformity need their pool laws if enabled. |
| `Std/UnitDeadlock` | `Marked.Std.heldA_split` | Split a held lock fraction into a held and an unheld fraction. The independent `Std.heldA_split` retains its own [import](../../../Silmaril/SSA/ParallelAudit/Shares/Thms.lean). |

See the [separation-logic comparison](../ssa-v2/comparisons/revisions-dec16.md)
for the distinction between base and concurrent judgments.
The [default import at `d0f1526`](ssa-krishnaswami-atomic.md) includes
these names and the [atomic fault-freedom theorem](ssa-krishnaswami-599.md).
That theorem uses a stronger allocation premise.

## Source identity and checks

The Git tree for `lean/` is `80a6d4d053f55f5a340982478d80ca0caec90b90`.
Apply the [file delta](../ssa-v2/delta-marked.tsv) to the
[preceding tables](ssa-krishnaswami-9ba.md#finding-names-and-checking-the-port).
Eleven Lean files and four notes changed. The source umbrella is
unchanged, so its new header is marked `header-only`. The
source removed three helpers from `Conc/ValidTot`. Earlier clients
still have `Ref.postT_wkD16`, `Ref.postT_set_subsetD16` and
`Ref.supports_postTD16`.

All 628 source topics are reachable. The preceding name rules still
identify the kernel declarations for all 18,100 public types, including
10,950 explicit theorems, and 2,628 definition values. Comparing the
source build with the library required definitional equality for 854
types and 273 values. The rest matched structurally. The comparison
excludes proof-term identity and private or generated helpers.

```sh
lake build --wfail +Silmaril.SSA.KrishnaswamiMarked.Thms
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiMarked.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/Marked.lean
lake env lean -DwarningAsError=true --run tests/ssa/krishnaswami/ClosureAudit.lean 637 \
  KrishnaswamiMarked Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 \
  KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
```

The [client](../../../tests/ssa/krishnaswami/Marked.lean) checks the names
and verifies that the umbrella introduces no constants. The
[audit](../../../tests/ssa/krishnaswami/ClosureAudit.lean) includes nine
historical topics, follows hidden proofs and permits only `propext`,
`Classical.choice` and `Quot.sound`.
