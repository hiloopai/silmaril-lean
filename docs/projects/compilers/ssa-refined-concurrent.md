# Substitution in Neel Krishnaswami’s concurrent SSA calculus

**Neel Krishnaswami** designed the calculus and wrote the original Lean
development in *ssa-v2*. Silmaril uses his work with his permission.
The [notice](../../../NOTICES/KrishnaswamiSSA/README.md) identifies the
source revision. See the [port guide and scholarly references](../ssa-krishnaswami.md#sources-cited-by-the-development),
including Ghalayini and Krishnaswami’s
[*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2).
Third-party works retain their attribution and terms.

Import [`Silmaril.SSA.RefinedConcurrent.Thms`](../../../Silmaril/SSA/RefinedConcurrent/Thms.lean).
The [definitions](../../../Silmaril/SSA/RefinedConcurrent/Defs.lean) and
the results below are new Silmaril work in `SSA.RefinedConcurrent`.
They use the public headers of the original development.

## S4. Can a label be substituted for the current exit?

See `notes/concurrent/theorems.md` §6.1, `proofs-syntax.md` (S4)
and `syntax.md` §3. Krishnaswami proved syntactic substitution excluding
the read-only invariant rule in `lean/SSA/Conc/MetaStoup.lean` and
`MetaThen.lean`. The restriction matters even for a read that leaves
memory unchanged.

| Result | Scope |
| --- | --- |
| `stoup_fails`, `label_stoup_fails` | Counterexamples for regions and labels, to both typing and equational substitution in the full pinned rules. |
| `weakRead_valid`, `read_bound` | All operation specifications are valid. Each consecutive read in a typing requires a separate cell. |
| `eliminate_ro`, `check_no_ro` | Exactly the judgments derivable without `roInv` have a `Checked` derivation. |
| `subst_region`, `subst_label` | Syntactic substitution with exact effect or label type for checked bodies. |
| `subst_eq_region`, `subst_eq_label` | Simultaneous replacement on both sides. All four partial typings and the two equations are premises. Only the body typings must be checked. |
| `valid_region`, `valid_label` | Semantic substitution for arbitrary valid typings, in either mode with the same effect predicates. |

### Why unrestricted syntactic substitution fails

Use the standard heap machine, thread model and effects. Keep all of
Krishnaswami’s specifications except for the read postcondition. Weaken
that postcondition to the universal set. A read still needs the indicated
cell, and the machine still leaves it in place. The weaker triple permits
an empty heap after a read. Thus the typing rule for an action must
justify the continuation using only the remaining frame at that heap.

Start with one cell. Read and jump with unit. The rule `roInv` gives
back the cell at the exit, because the effect is read-only. The replacement
label can read the cell again. Both premises are total. After syntactic
substitution the same term contains two consecutive reads and starts with
one cell. The [proof](../../../Silmaril/Proofs/SSA/RefinedConcurrent/Read.lean)
counts reads through jumps and abstractions and bounds this count by the
size of the initial heap, by induction over **all four** judgment forms.
The bound also applies to both sides of any equation.

Consequently no typing of the substituted body at that precondition exists
in either mode, even with a different effect. Forgetting totality and
taking reflexivity supplies the input equations, yet even reflexivity of
the substituted term is underivable. Abstraction yields the same
obstruction at a label. The example uses no custom laws. It refutes the
general claim for valid specifications, leaving the question for the
unchanged standard read specification separate.

### Two positive results

`Promises M A` requires every old exit domain of `M` to entail the
invariant `A`. `Checked` permits `roInv` with this condition throughout
the body derivation. Narrowing, consequence, framing and sequencing
then simulate each such use. Substitution requires substitution-closed
laws and a replacement whose mode is below the body’s mode. The
replacement derivation may use all rules. This gives a sufficient
criterion and does not characterize all substitutable terms.

Semantic substitution uses Krishnaswami’s `CTm.den_ssubst` and the
validity rules for explicit stoup binding. It assumes machine
equivariance, (W1) and semantic validity of the two inputs, including
their effects. It has no restriction on read-only invariants. It makes
no claim that a valid typing has a syntactic derivation.

## Reproduce the checks

```sh
make check CHECK_TARGETS='+Silmaril.SSA.RefinedConcurrent.Thms'
lake env leanchecker --fresh Silmaril.SSA.RefinedConcurrent.Thms
scripts/check-layout.sh
dir=$(mktemp -d)
{
  echo 'import Silmaril.SSA.RefinedConcurrent.Thms'
  sed -nE 's/^theorem ([^ ]+).*/#print axioms SSA.RefinedConcurrent.\1/p' \
    Silmaril/SSA/RefinedConcurrent/Thms.lean
} > "$dir/Audit.lean"
lake env lean -DwarningAsError=true --root="$dir" "$dir/Audit.lean"
```
