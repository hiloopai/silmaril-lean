# Can a redirected allocation separate the final record equations?

**Neel Krishnaswami**, *ssa-v2*, [source notice](../../../../../NOTICES/KrishnaswamiSSA/README.md),
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
These are new Silmaril proofs about his [123-rule calculus](../../../Krishnaswami/Ref/Sound/Defs.lean).

**A sound pointwise test using this allocator cannot separate either
equation in a sequential data context.** In every context, even one
selected address outside the old environment's support is unsound.
The unrestricted syntactic equations remain open here.

## The question

In `notes/lab-assertions.md` §§4.1 and 4.11, a meet takes the same
equation at two records with the same stoup. Hiding takes one equation
in the witness context. Its labels and stoup are weakened. Its input
record may depend on the witness. Each [premise](../../../BaseRuleRepair/Records/Defs.lean)
includes both partial typings without entry effect promises. The two
conclusion typings follow by `Der.meet` or `Der.exLab`. The obligation
is the equation at the union or the existential domain of each entry.

The argument-binder step in `notes/lab-assertions-theory.md` and
`notes/lab-assertions-proof.md`, §1.9, can fail with a weak allocator
contract. [Earlier tests](../../../RecordObstruction/README.md)
explain why checking an existing location variable in both premises
cannot give a counterexample. Could one choose *different* targets
according to the record, testing just one input of the conclusion?

## An exact criterion for pointwise tests

Use the [extended signature](../Defs.lean) of the
[S4 counterexample](../../../../../docs/projects/compilers/ssa-v2/comparisons/base-extra-action.md).
The five built-ins keep their contracts. The extra `reserve` stores its
argument but promises only that value or an arbitrary pointer. We use
`Der (specs N) (effects N)` with no region axioms or rule exclusions.

[External redirection](Defs.lean) supplies a parameter `a` to both
labels and replaces the input of `reserve` by the pointer to `a`.
It leaves isolated child threads and all other instructions intact.
Fix the stoup, record, environment `γ`, entry and argument `x`,
admitted footprint `p`, frame `f` and whole heap `w = p · f`.
A selector may use all of these to decide whether to test `a`.
`SoundAt` says that **at this point alone**, every derivable typed
equation passes the outcome test whenever both redirected endpoints
also have derivable partial typings.

| [Theorem](Thms.lean) | What follows |
| --- | --- |
| `SoundAt.visible` | Necessarily `a ∈ supp γ`. This holds for arbitrary context sorts and heaps. An address found only in `x` or `w` cannot qualify. |
| `Exposed.matches`, `Exposed.meet`, `Exposed.ex` | If a support-preserving substitution exposes `a` as a location variable, the original premise equations force agreement. No test of redirected endpoint typings is needed. |
| `soundAt_iff` | In a context of locations, stored values, zero, unit, sums and products, the support condition is also sufficient. |
| `SoundAt.meet`, `SoundAt.ex` | Every sound test of the **final** equation passes in such a context. The argument and witness sorts are arbitrary. No consistency with the selector at the premises is needed. |

### Why a hidden target fails

The [two programs](Defs.lean) ignore the entry argument. Each obtains
an address, inhales a zero cell there, repeats and loops. The direct
producer generates a fresh name. The opaque one generates a fallback
name and uses `reserve` to store it. A determinate exhale returns the
stored pointer, using the fallback if the pointer occurs in `γ`.
Even the weak contract thus suffices to prove a fresh result.

[Replacement](../../../../Proofs/SSA/BaseInsertion/Signature/RecordTests/Equation.lean)
identifies the producers with a common specification statement in the
original context. Unit thunks compose the claims without adding a
name to a replacement proof. `test_eq` gives **both typings and the
equation at every record**. `external_type` types both changed labels
even at records mentioning the target.

At a hidden target each invocation of the redirected producer returns that address.
The first claim either conflicts or makes the second conflict.
[`opaque_out` and `direct_out`](../../../../Proofs/SSA/BaseInsertion/Signature/RecordTests/Outcomes.lean)
compute the [outcomes](../../../Krishnaswami/Run/Defs/Defs.lean) on
every whole heap. They are `some ∅` and `some {none}` respectively.
Both sides are fault-free and have no successful exits. Only the direct side can diverge.

For the converse, [reconstruct the environment](../../../../Proofs/SSA/BaseInsertion/Signature/RecordTests/Data.lean)
with pair, injection and pointer constructors. Each substitution
preserves support for **all** valuations. Apply the existing
redirection invariant at the exposed variable. At a meet one premise
covers the footprint. For hiding, lift the substitution and variable
past the witness for that footprint.

## Scope

The result excludes requiring these outcomes to agree at points
chosen independently of the program pair, even with the typing test.
It leaves open other signatures, term-dependent tests and relations
that do not require pointwise equality of these outcomes. In mixed
contexts the converse is proved for exposed addresses. We have no
converse here for a name occurring only as a thread or lock identifier.
See also the [positive record results](../../../BaseRecordEquality/README.md).

## Public client

Save as `Client.lean`.

```lean
import Silmaril.SSA.BaseInsertion.Signature.RecordTests.Thms

open SSA Ref Nom SepAlg BaseRuleRepair BaseInsertion.Signature RecordTests
noncomputable section
local notation "I" => model ℕ
local notation "T" => TypedEquation (specs ℕ) (effects ℕ)

-- An entry that can be called with any address on the empty heap.
private abbrev E : LTyR I [] (.arr loc) := .arr loc .emp .none

example : T E (test .opaque) (test .direct) E := test_eq E E

-- Redirect to the argument itself. Even owning the address in the frame
-- cannot make this single point a sound requirement on equations.
example (a : ℕ) : ¬ SoundAt E E () a (Heap.single a (.num 0)) a := by
  intro h
  have hx := h.visible
  rw [Std.supp_punit] at hx
  exact Finset.notMem_empty a hx

-- This context has no variable of sort loc.
private abbrev G : Ctx sig := [.prod (.sum .unit value) .unit]
private theorem data : ∀ B ∈ G, DataSort B := by
  simp [G, DataSort, value]

variable {k l : sig.LTy} {L : LTyR I G l} {M R : LTyR I G k}
  {t u : RTm I G l (.lab k)} {γ : (model ℕ).env G} {x : (model ℕ).lab k}
  {a : ℕ} {p f w : Heap ℕ}

example (d : T L t u M) (e : T L t u R)
    (hp : p ∈ (M.meet R).at γ x) (j : Join p f w)
    (h : SoundAt L (M.meet R) γ x w a) : Matches t u γ x w a :=
  SoundAt.meet data h d e hp j

example {A : sig.Ty} {B : LTyR I (A :: G) k}
    (d : T L.wk t.wk u.wk B) (hp : p ∈ B.ex.at γ x) (j : Join p f w)
    (h : SoundAt L B.ex γ x w a) : Matches t u γ x w a :=
  SoundAt.ex data h d hp j
```

```sh
root=Silmaril.SSA.BaseInsertion.Signature
lake build --wfail "+$root.Thms" "+$root.RecordTests.Thms"
make check CHECK_TARGETS="+$root.Thms +$root.RecordTests.Thms"
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$root.RecordTests.Thms"
```
