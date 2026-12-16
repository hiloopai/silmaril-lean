# Neel Krishnaswami’s SSA — typed C2 for allocation chains

**Neel Krishnaswami** wrote *ssa-v2*, including the sequential assertion
calculus and conjecture C2 in `notes/lab-assertions.md` §6.4. See
[the attribution and permission notice](../../../../NOTICES/KrishnaswamiSSA/README.md)
for revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
These new Silmaril proofs use the unchanged original rule table.

## Theorem

**Two typed allocation chains have a derivable equation at their given
contract exactly when they are semantically equal.** Each program
allocates any finite number of cells and jumps with a pure value.
Initializers may use earlier addresses. The input heap size, frame size
and number of live private names are unrestricted. A refinement can
depend on the entire input or final heap. The two chains need no given
correspondence, order or length proof.

See [`typed_iff`](Thms.lean). Names form an infinite type with decidable
equality. The table is `Std.specs` with `HeapTypicality.effects`, with
no additional region axioms. The typings are partial derivations with
possibly different grades. As in the pin, assertions are equivariant
predicates and entailments can use semantic reasoning.

## An exact test without supplied derivations

[`equation_iff`](Thms.lean) gives necessary and sufficient conditions.

1. Each term passes its own [uniform exclusion test](../Chains/README.md)
   on the admitted inputs at the requested exit.
2. For every parameter environment admitting at least one input heap,
   the two terms can [produce](Defs.lean) the same value and the same
   heap of newly created cells. This test ignores the input heap.

The test in step 2 is existential. Each step picks an address fresh
for the parameters and previous bindings. The two sequences of picks
can differ. `match_iff` identifies this test with equality of the
machine's nominal outcomes at **any one** initial heap at those
parameters, even the empty heap when the precondition excludes it.
This characterizes agreement. The two separate tests in step 1
account for typability of the postcondition.

`derive` accepts the existential comparison and both typings.
`support_iff` needs no supplied typings if the number of distinct
addresses in parameter and heap support outside the heap domain is
uniformly bounded. Neither theorem is a decision procedure for
arbitrary assertions.

## How the original rules suffice

| Pinned source | New proof |
| --- | --- |
| `lean/SSA/Nom/Restriction.lean`, `Run/Defs.lean` | [Align](../../../Proofs/SSA/TypedCompleteness/ChainEquations/Outcomes.lean) concrete outcomes by a permutation fixing the parameters and input. Cancel the preserved heap. |
| `lean/SSA/Ref/Sound.lean`, `Lab/Eqv.lean` | [Factor](../../../Proofs/SSA/TypedCompleteness/ChainEquations/Congruence.lean) an allocation through a label with a fresh post, apply congruence there and use [S8](../../../../docs/ssa/guides/ssa-sequential-exits.md) to inline. Ordinary action congruence alone lacks the freshness premise. |
| `lean/SSA/Std/Specs.lean`, `Model/Heap.lean` | [Select](../../../Proofs/SSA/TypedCompleteness/ChainEquations/Select.lean) the cell of the right chain corresponding to the first allocation of the left. The singleton determines its contents and its complement uniquely. |
| `lean/SSA/Ref/{Replace,GhostComm,Sim}.lean` | [Move](../../../Proofs/SSA/TypedCompleteness/ChainEquations/Branch.lean) that allocation to the front, [compare](../../../Proofs/SSA/TypedCompleteness/ChainEquations/Compare.lean) the tails and restore the contract. |

The selected initializer may mention earlier names in the right
chain. On its branch the stored value equals the left initializer
in the original context. First rewrite to that independent value,
then use [adjacent exchange](../Exchange/README.md). Equivariance
extends a comparison at one fresh address to every fresh address.

The list of possible positions is finite and depends only on syntax.
Disjunction combines the branches into **one derivation for all
inputs**, even when different inputs need different permutations.
[Exit transport](../Permissive/README.md) recovers the specified
contract from the permissive equation. No vector replacement is used.

The proof relies on every allocated cell remaining in the final heap
with its initial content. Intervening writes or frees can destroy this
evidence. Mixed heap programs remain outside this result.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.TypedCompleteness.ChainEquations.Thms
make check CHECK_TARGETS='+Silmaril.SSA.TypedCompleteness.ChainEquations.Thms'
```

Save as `ChainEquationsClient.lean` and run
`lake env lean -DautoImplicit=false -DwarningAsError=true ChainEquationsClient.lean`.

```lean
module
import Silmaril.SSA.TypedCompleteness.ChainEquations.Thms

open SSA SSA.Ref SSA.Std SSA.HeapTypicality SSA.TypedCompleteness
open SSA.TypedCompleteness.Chains (Chain)

-- One empty-heap comparison per admitted environment suffices.
-- The two typings can demand nonempty heaps of unbounded sizes.
example {Γ : Ctx sig} {A : sig.Ty} (P : Assn (model ℕ) Γ)
    (L : LTyR (model ℕ) Γ (.arr A)) (r s : RTm (model ℕ) Γ (.arr A) .reg)
    (hr : Chain r) (hs : Chain s)
    (tr : Der (specs ℕ) (effects ℕ) (.reg .part L r P Fx.none))
    (ts : Der (specs ℕ) (effects ℕ) (.reg .part L s P Fx.none))
    (h : ∀ γ, (P.sat γ).Nonempty →
      (model ℕ).M.out (r.den γ) SepAlg.emp = (model ℕ).M.out (s.den γ) SepAlg.emp) :
    Der (specs ℕ) (effects ℕ) (.eqReg L r s P) :=
  ChainEquations.derive hr hs tr ts fun γ hx =>
    (ChainEquations.match_iff hr hs γ SepAlg.emp).mpr (h γ hx)

#print axioms SSA.TypedCompleteness.ChainEquations.typed_iff
#print axioms SSA.TypedCompleteness.ChainEquations.equation_iff
```
