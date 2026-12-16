# Neel Krishnaswami’s SSA — comparison on exact heaps

**Neel Krishnaswami** posed C2 in *ssa-v2*,
`notes/lab-assertions.md` §6.4. See the
[notice](../../../../NOTICES/KrishnaswamiSSA/README.md) for revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
These new Silmaril proofs use the unchanged standard heap and rules.

## Result

[**`typedC2_iff_exact`**](Thms.lean) shows that full typed C2 is
equivalent to [`ExactC2`](Defs.lean). In the latter problem the two
programs are direct blocks, with a universal postcondition, and for each
parameter environment there is **at most one** admitted heap. Check only
that the left side is safe and the two nominal outcomes agree there.
No separate typing derivations are needed for this test.

The [full typed problem](../Defs.lean) permits multiple exits, arbitrary
postconditions and unbounded heaps. It assumes two actual partial typings
at the requested contract. This reduction uses
[syntactic flattening](../Direct/README.md) and
[exit transport](../Permissive/README.md). It does not require upward
closure, an externally supplied footprint, or an extended rule table.

Two applications already give unconditional results about direct blocks.

* `total` derives total deterministic nonblocking typing at the universal
  post from bare safety alone, even on unbounded input heaps.
* `one` derives an equation from the same bare comparison if at most
  one allocation occurs on each path of the left program. The right
  program has no such restriction. `one_iff` gives equivalence with
  framed semantic validity at arbitrary exits admitting both typings.

## Proof and source correspondence

| Source in the pin | New declarations | Argument |
| --- | --- | --- |
| `lean/SSA/Run/{ComposeEnd,Prefix}.lean`, `Std/Model.lean` | `single`, `replay` | [One outcome](../../../Proofs/SSA/TypedCompleteness/Core/Safety.lean) and [removal of untouched cells](../../../Proofs/SSA/TypedCompleteness/Core/Replay.lean). |
| `lean/SSA/Nom/Restriction.lean`, `Model/Heap.lean` | `cancel`, `shared` | [Cancel a common frame](../../../Proofs/SSA/TypedCompleteness/Core/Cancel.lean) after aligning nominal representatives. |
| `lean/SSA/Ref/{Assn,Sound,Replace}.lean` | `total`, `one`, `one_iff`, `typedC2_iff_exact` | [Name the smaller heap and frame the equation](../../../Proofs/SSA/TypedCompleteness/Core/Reduction.lean). |

For a safe block of depth at most `d`, `replay` identifies at most
`d` addresses to retain. Removing heap cells elsewhere preserves safety,
the concrete return, all the chosen private binders and the final heap
minus those same cells. Choose the binders away from any specified
finite set. Choose both executions away from the **support** of the
input, which includes dangling pointers. Then the permutation aligning
their outputs can fix the removed heap pointwise.

Keep the union of the two sets of addresses. On that subheap, safety
and nominal equality still hold. **The subheap need not satisfy the
original precondition.** The auxiliary assertion admits all safe,
agreeing inputs of size at most `d + e` for the two depths.
[One ghost sort](../../HeapTypicality/Blocks/Thms.lean) names such an
input. Existential elimination and framing yield one derivation on
all original inputs. Exit transport restores restrictive contracts.

The [general theorem](../Complete/README.md) handles mixed blocks
with several surviving names. The bound in `one` counts
syntactic allocations, even those whose cells are later freed. The
original [untyped C2](../../AllocationFreshness/README.md) is false.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.TypedCompleteness.Core.Thms
make check CHECK_TARGETS='+Silmaril.SSA.TypedCompleteness.Core.Thms'
```

Save as `CoreClient.lean` and run
`lake env lean -DautoImplicit=false -DwarningAsError=true CoreClient.lean`.

```lean
module
import Silmaril.SSA.TypedCompleteness.Core.Thms

open SSA SSA.Ref SSA.Std SSA.HeapTypicality SSA.TypedCompleteness

-- Compare an arbitrary block with a pure jump on unbounded inputs.
-- No typing or safety premise on that block is needed.
example {Γ : Ctx sig} {A : sig.Ty} {d n : ℕ} (v : Tm sig .pure Γ A)
    (s : RTm (model ℕ) Γ (.arr A) .reg) (hs : Block A d n s)
    (P : Assn (model ℕ) Γ)
    (eq : ∀ γ w, w ∈ P.sat γ →
      (model ℕ).M.out (Tree.ret ((model ℕ).val v γ)) w = (model ℕ).M.out (s.den γ) w) :
    Der (specs ℕ) (effects ℕ) (.eqReg (.arr A .top .one) s (.app .stoup v) P) :=
  (Core.one (.jump (d := 0) (n := 0) v) hs (Nat.zero_le 1)
    (fun γ w hw => ⟨(model ℕ).M.not_faults_ret, eq γ w hw⟩)).symmReg

#print axioms SSA.TypedCompleteness.Core.shared
#print axioms SSA.TypedCompleteness.Core.typedC2_iff_exact
```
