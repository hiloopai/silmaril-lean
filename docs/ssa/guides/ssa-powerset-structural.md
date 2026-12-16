# Weakening and substitution in Neel Krishnaswami’s powerset SSA

Neel Krishnaswami’s *ssa-v2*, `notes/lab-assertions-powerset.md` §7.1
(lines 1316–1332), lists S2–S4 as properties to prove. The note gives
a strategy for S4 and identifies an obstacle with framing. The results
below are new Silmaril proofs for the historical powerset calculus
with the full predicate oracle. See the [notice][notice] for attribution
and revision `80df7eaef18731316a51ccf036a32b6eb662b033`.

**All three rules hold for one finite typing or equation derivation.**
For equations, S2 and S3 require substitution closure of signature
leaves. S4 allows structural frames in both premises and needs no
closure of the leaves. It uses a fixed logical sort per instruction,
as in §1.1. In particular these results cover the four heap contracts
and all seven heap equation schemas.

## The judgement

In the [finite rules][rules], `Proof C Ax r s U Q` equates two
regions or two labels. `U` describes the heap on entry and `Q` the
heap at the continuation supplied by the stoup. Both can depend on
the logical parameters `i` and the immutable data environment `γ`.
A label refinement also depends on its argument. Each proof is one
finite tree for **all** these inputs. Infinite parameter sets, heaps
and instruction result types are allowed.

The oracle supplies predicates, true inclusions and extensional
equality of pure values. There is no rule inferring finite equations
from a family of [pointwise equations][point] or from equality of
program behaviours. The earlier [normalization theorem][normal]
reconstructs finite **typings** from the contract transformer. The
S4 proof uses this theorem to type the two substituted terms and
keeps the premise equations as subproofs.

## S2 and S3 for both data and refinements

Names in this guide are relative to
[`Silmaril.SSA.PowersetStructural`][api]. For a simultaneous pure
substitution `σ : Subst Γ Δ`, define
`pull σ U i δ = U i (C.interp.subst σ δ)`. Reindex the stoup refinement
in exactly the same way. The logical parameters and the heap remain
unchanged.

| Context operation | Typing | Equation |
| --- | --- | --- |
| Add a fresh variable of any data type (S2) | `typing_wk` | `proof_wk` |
| Rename all variables | `typing_ren` | `proof_ren` |
| Substitute a pure value for the newest variable (S3) | `typing_subst₁` | `proof_subst₁` |
| Simultaneously substitute for all variables | `typing_subst` | `proof_subst` |

The [induction][data] lifts the substitution under data binders,
including existential closure, and twice under pair elimination.
`pull_lift` keeps the bound variable fresh. `witness_subst` transports
the contract ghost and frame together before the result is bound.
The loop case reindexes the invariant, and the uniformity case
transports the equation between the two loop bodies while preserving
purity. The original finite rules allow input-dependent ghost sorts
and logical parameters in `Type u`. For the [frame-free grammar][frame],
`free_wk`, `free_subst₁` and `free_subst` retain the simulation flag and
use `Ghosts C` to recover normal typing premises.

### Which signature equations survive?

[`SubstClosed C Ax`][defs] asks only about the leaves of the proof.

- For the printed §4.7 `ax` rule, `Instances C Ax` chooses **one**
  declared equation and one substitution for the entire leaf.
  `instances_closed` composes substitutions. `instances_iff` keeps
  an already closed table unchanged. This construction alone gives
  no guarantee of stability under framing.
- `fromSchemas C A` allows different footprint witnesses at different
  inputs. `schemas_closed` gives a sufficient condition on the schema.
  `heap_change` verifies it for read, write-same, write-write,
  write-free, alloc-write, alloc-free and independent exchange.
  `heap_closed` applies the result to the actual heap rules.
  `uniform_closed` covers the larger family in the [C1 example][c1].
  [`PowersetFrame.schemas_stable`][frame] supplies frame stability
  for all leaves of this form.

These are two ways of specifying leaves. No identification of their
equation theories is needed. The typing results require neither
closure condition.

## S4 for regions and labels

Write `r.ssubst u` for replacing the continuation of receiver `r`
by label `u`. The intermediate refinement `K` must agree on both
sides of this connection. For example, it can require that a cell
holds the value delivered to the inserted label.

| Premises at the common `K` | Result | Additional leaf condition |
| --- | --- | --- |
| Typed receiver and inserted label, either framed | `typing_ssubst` | None |
| Receiver equation and one fixed typed label | `proof_ssubst_same` | None |
| Receiver and label equations, either framed | `proof_ssubst` | None |
| Frame-free receiver equation and one fixed label with any finite typing | `free_ssubst_same` | None |
| Frame-free receiver and inserted equations | `free_ssubst` | None |
| Only the receiver equation is frame-free, insertion is an arbitrary `Proof` | `free_ssubst_of_proof` | `PowersetFrame.Stable C Ax` |

The last three results give frame-free proofs. The other results
permit structural framing in the conclusion. In the two-equation
cases the conclusion relates `r.ssubst u` to `s.ssubst v`.
Substituting the *same* label on both sides is only a special case.
The original `Proof` admits pure uniformity. `Free` with flag `true`
also admits effectful simulation. `free_ssubst` preserves either
flag shared by the premises.

The note proposes first eliminating `frame` (S5). A direct induction
through a framed receiver would need to remove the frame from the
inserted label’s assumptions and promises. The [proof here][stoup]
avoids that step.

1. `need_ssubst` proves that the largest domain for the composite
   at exit `Q` is `need C r (need C u Q)`. Thus `typing_ssubst_iff`
   also splits a finite typing at a **single** intermediate refinement.
2. Congruence for `let k` (§4.4) joins the two equation proofs.
   Apply `let k` β (§4.5) to both endpoints, with both required
   typings supplied by normalization. This gives one finite proof.
3. For a frame-free conclusion from a framed insertion, use S5 on
   that insertion. This is where the last row uses frame stability.

S4 and the frame-free results use logical parameters in `Type`
and [`Ghosts C`][ghosts], which identifies each instruction’s ghost
type at every input with its declared sort. That sort may be empty.
Contract validity is unnecessary for these derivability theorems.
The proof gives no decision procedure or normalization result for
a restricted assertion language.

The later base calculus has a different restriction. In
`lab-assertions-theory.md` §1.6, Krishnaswami asserts S4 for receivers
that avoid read-only invariance on the replaced stoup. Requiring the
inserted labels to avoid it too would weaken that claim.
`lab-assertions.md` (lines 2354–2360) describes the extension to effects
in label types as an expectation. See the [base insertion results][base]
for counterexamples and sufficient conditions. The historical powerset
rules have no read-only invariance rule or such effect annotations.

## Reproduce

The [public clients][checks] weaken a known-cell read, substitute
for its content variable, then compose two changing equations under
an environment-dependent frame. The receiver reads the cell and the
inserted label reads it again. The resulting program can jump with
the known value while preserving the cell and frame. Here is a
standalone client for the unframed case.

```lean
import Silmaril.SSA.PowersetStructural.Thms

open SSA Silmaril.SSA
open AssertionPowerset HeapTheory PowersetC1.Finite PowersetNormal PowersetStructural

example (D : Data) [DecidableEq D.Loc] {Γ : Ctx D.sig}
    (l : Tm D.sig .pure Γ D.addr) (v : Tm D.sig .pure Γ D.value) :
    Proof D.spec (fromSchemas D.spec (Law D)) (I := Unit)
      ((load D l).ssubst (.lam (load D l.wk))) (.app .stoup v)
      (fun _ γ _ => {Heap.cell (D.spec.interp.interpP l γ) (D.spec.interp.interpP v γ)})
      (fun _ γ x => {Heap.cell (D.spec.interp.interpP l γ) x}) :=
  proof_ssubst (heapGhosts D) (known_read D l v) (read_label D l)

#print axioms proof_subst
#print axioms proof_ssubst
#print axioms free_ssubst_of_proof
#print axioms heap_closed
```

```sh
lake build --wfail +Silmaril.SSA.PowersetStructural.Checks
make check CHECK_TARGETS="+Silmaril.SSA.PowersetStructural.Checks +Silmaril.SSA.PowersetStructural.Thms"
lake env leanchecker --fresh Silmaril.SSA.PowersetStructural.Checks
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/PowersetStructural/Thms.lean
[defs]: ../../../Silmaril/SSA/PowersetStructural/Defs.lean
[data]: ../../../Silmaril/Proofs/SSA/PowersetStructural/Data.lean
[stoup]: ../../../Silmaril/Proofs/SSA/PowersetStructural/Stoup.lean
[checks]: ../../../Silmaril/SSA/PowersetStructural/Checks.lean
[rules]: ../../../Silmaril/SSA/PowersetC1/Rules.lean
[point]: ../../../Silmaril/SSA/AssertionPowerset/Equations/Thms.lean
[normal]: ../../../Silmaril/SSA/PowersetNormal/Thms.lean
[ghosts]: ../../../Silmaril/SSA/PowersetNormal/Defs.lean
[frame]: ../../../Silmaril/SSA/PowersetFrame/Thms.lean
[c1]: ssa-powerset-c1.md
[base]: ../ssa-v2/comparisons/base-insertion.md
