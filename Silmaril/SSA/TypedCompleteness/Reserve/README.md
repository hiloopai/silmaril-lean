# Neel Krishnaswami’s SSA — reserve the fresh cells first

**Neel Krishnaswami** posed C2 in *ssa-v2*,
`notes/lab-assertions.md` §6.4. See the
[notice](../../../../NOTICES/KrishnaswamiSSA/README.md) for revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
The normalization and its proofs are new Silmaril work. The semantics,
action specifications and equality rules are the original ones.

## Result

[**`normalize`**](Thms.lean) constructs a derivably equal program
that starts by allocating exactly `k` zero cells. Its remaining
control tree contains **no allocation**. Choose any `k` at least
the supplied syntactic bound on allocations per path. The result
has the same parameters, input assertion and refined exit as the
original.

The input is [exact](../../HeapTypicality/Blocks/Defs.lean), meaning
each environment admits at most one owned heap. The original term is
a direct real single-exit heap block satisfying its semantic contract.
At the universal exit, [`prepare`](Thms.lean) needs only safety on
the bare heaps. The [exact-input reduction](../Core/README.md) explains
why this setting suffices for typed C2.

Initializers can depend on all preceding results. Reads, writes,
frees and branches can intervene. Unused cells are freed. A private
address can survive as a pointer even after its cell is freed.
The proof preserves the whole nominal outcome, including all such
references. It concerns the standard infinite-name heap with
infallible fresh allocation. It gives no allocation-cost, peak-memory
or finite-address-space guarantee.

## API and source correspondence

| Source in the pin | New API and proof |
| --- | --- |
| `lean/SSA/Ref/{Assn,Sound}.lean` | [`plug`](../../../Proofs/SSA/TypedCompleteness/Reserve/Plug.lean) uses continuation safety as the intermediate assertion. [Action congruence](../../../Proofs/SSA/TypedCompleteness/Reserve/Congruence.lean) factors the action through a label carrying fresh outcomes. |
| `lean/SSA/Std/{Model,Specs}.lean`, `Ref/Replace.lean` | [`commute`](../../../Proofs/SSA/TypedCompleteness/Reserve/Commute.lean) moves a reservation past an action, preserving both returned values. [Initialization](../../../Proofs/SSA/TypedCompleteness/Reserve/Initialize.lean) writes the actual initializer when the original allocation is reached. |
| `lean/SSA/Lab/{Eqv,SubstLemmas}.lean` | [Control conversions](../../../Proofs/SSA/TypedCompleteness/Reserve/Control.lean) move reservations through pure bindings and branches. [S8](../../RestrictiveExits/Sequential/Thms.lean) transfers these equations to the typed syntax. |
| `notes/lab-assertions.md` §6.4 | [`Prepared`](Defs.lean), `Prepared.block`, `Prepared.rename`, [`prepare`, `normalize`](../../../Proofs/SSA/TypedCompleteness/Reserve/Prepare.lean). |

[Pull one cell forward](../../../Proofs/SSA/TypedCompleteness/Reserve/Pull.lean)
by structural induction, decreasing the remaining allocation bound.
At a jump, allocating and immediately freeing a cell has the same
outcome. At a case, pull a cell out of each arm before using sum eta.
Repeat at the exact input determined by the previous action result.

The primitive comparisons use the original
[one-name theorem](../Core/Thms.lean) or
[independent allocation exchange](../Exchange/README.md) on short
prefixes. No vector replacement rule is added. The [completeness proof](../Complete/README.md)
aligns the hidden names of two independently prepared programs.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.TypedCompleteness.Reserve.Thms
make check CHECK_TARGETS='+Silmaril.SSA.TypedCompleteness.Reserve.Thms'
```

Save as `ReserveClient.lean` and run
`lake env lean -DautoImplicit=false -DwarningAsError=true ReserveClient.lean`.

```lean
module
import Silmaril.SSA.TypedCompleteness.Reserve.Thms

open SSA SSA.Ref SSA.Std SSA.HeapTypicality SSA.TypedCompleteness

-- Even a pure jump can be represented with k reservations.
-- The final heap must be empty, so these cells cannot leak.
example {Γ : Ctx sig} {A : sig.Ty} (v : Tm sig .pure Γ A) (k : ℕ) :
    ∃ t, Reserve.Prepared A k t ∧ Der (specs ℕ) (effects ℕ)
      (.eqReg (.arr A .emp .one) (.app .stoup v) t .emp) := by
  have hr : Block (N := ℕ) A 0 0 (.app .stoup v) := .jump v
  have hp : Exact (Assn.emp (I := model ℕ) (Γ := Γ)) := fun _ _ h _ h' => h.trans h'.symm
  refine Reserve.normalize hr (Nat.zero_le k) hp ?_
  exact (local_iff_typ hr hp.named).mp (by
    intro γ w hw
    refine ⟨(model ℕ).M.not_faults_ret, fun _ _ _ hx _ _ => ?_⟩
    rw [((model ℕ).M.exits_ret_iff.mp hx).2.2]
    exact hw)

#print axioms SSA.TypedCompleteness.Reserve.commute
#print axioms SSA.TypedCompleteness.Reserve.normalize
```
