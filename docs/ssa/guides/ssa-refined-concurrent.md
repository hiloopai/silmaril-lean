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
theorems live in `SSA.RefinedConcurrent`. The S4 results are new
Silmaril proofs. The S7 section identifies the adapted rules and
compares the proofs with Krishnaswami’s later work.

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

## S7. Does a pure equality of the parent suffice for value replacement?

Yes, for partial typing with the revised fork premise and no
`eq-effect`. It preserves the exact effect. **Neel Krishnaswami**
introduced the rules and proved local replacement and value η for
bodies without inhale. Here a different proof also covers inhale in
partial mode, and covers globally available inhale annotations in
total mode. Two new counterexamples explain the boundaries.

### Sources and attribution

See *ssa-v2*, `notes/concurrent/syntax.md` §§3.8 and 3.11,
`equations.md` §§4.4 and 4.12, `theorems.md` §6.1 (S7) and
`notes/lab-assertions-fork.md` §9. The corresponding Lean paths
below are relative to `lean/SSA/`.

* At `2a270df09a4198d494481f6c0ecb2a50b605ac03`, decision 41 had
  moved annotation checks to the environments admitted by the
  conclusion. Decision 43, sharing pure facts with the child, was
  still a proposal in the notes.
* Krishnaswami implemented decision 43 in
  `711cf0cab4de013945e8ec850db0aa752b2a2165`. The ceiling, changed
  premises and chosen-fact rules here adapt his `Ref/Assn`,
  `Conc/Rules`, `Conc/MetaDerived` and `Conc/CtxTy`. The value
  substitution induction adapts his `Conc/MetaSubst` and
  `Conc/MetaAssn`.
* His `c046b5a25f9d52db2f3d726e183d5751a880fcc6` adds
  `Conc/MetaSimAt` and extends `Conc/MetaEtaVal`. His frame theorem
  keeps inhale annotations identical. His local substitution theorem
  uses `CTm.NoInhale`. The proofs by restricting intermediate exit
  domains and by contracting a split directly in the derivation are
  Silmaril additions. The counterexamples use the two-element value
  type from the [pinned syntax examples](ssa-concurrent-syntax.md#s7-which-side-needs-a-typing-proof).

### Which calculus?

`Updated Sg 𝓔 Ax share eqfx j` uses the original `CJudg`, `CTm`,
model, specifications and effects. `inherit_step` closes it under
unchanged `CStep` rules. The replacement constructors use
`SubDRev` for subtyping at an unreachable exit and the precise
`lockARev` and `heldARev` assertions from the
[revised headers](../ssa-krishnaswami-revised.md).
There is no (F9) assumption about the order at bottom. The typing
proofs use (F4) for thread effects via `𝓔.ThreadCongr`. Krishnaswami
proves it for the standard effects in `Std.eff_threadCongr`.

| Parameter | Meaning |
| --- | --- |
| `share = false` | Local side conditions from decision 41. The child is checked at the annotation alone. |
| `share = true` | Decision 43 adds the pure consequence of the parent precondition at each child. |
| `eqfx = false` | Both rules transferring effects along equations are excluded. All other typing rules, including read-only invariance, are available. |
| `eqfx = true` | Effect transfer is allowed. Both negative results still hold. |

`enable_sharing` and `enable_eq_effect` embed derivations
when the corresponding switch is enabled. Nothing changes the
original `CDer` or the separate `CDerRev`.

Let `B` be the transfer, `Q` the return formula and `F` the
retained frame. The largest amount of pure information available
is that some state satisfies `B ∗ F` at the current environment.
By `ceil_universal` this entails every pure consequence of
`B ∗ F`. By `child_at` the child's initial resource must satisfy
`obs(Q.lv, ∅) ∗ B` and the environment must satisfy that pure
fact. The parent resource is a separate existential witness. Its
frame is never transferred. The partial child may exit with any
observation. The total child must exit at the same level with an
empty lockset, and the transfer must have no held cell where the
parent precondition is inhabited. Both rules retain precision of
the transfer there and the effect `fork · (εc ∥ ε)`.

### Theorem index

| Krishnaswami’s construction | RefinedConcurrent API |
| --- | --- |
| `Assn.ceil`, congruence beside a frame | `ceil_pure`, `ceil_universal`, `ceil_subst`, `star_congr` |
| `CDerOn.fork_pure`, `forkTotal_pure`, fork congruence and a hole in the child | `child_pure`, `fork_pure`, `forkTotal_pure`, `cong_fork`, `child_hole`, `child_frame`, `child_subst` |
| `CTm.SimAt`, monotonicity, substitution and weakening | `Agree`, `agree_self`, `agree_mono`, `agree_pullback`, `agree_reindex`, `agree_wk`, `agree_subst`, `agree_values` |
| `CDerOn.simAtOK`, `simAt`, `simAt_lab` | `restrict_region`, `restrict_label`, `frame_region`, `frame_label`, `replace_assuming`, `replace_region`, `replace_label` |
| `rewrite_typing_at`, `rewrite_typing_lab_at`, `rewrite_left` | `rewrite_typing`, `rewrite_framed_label`, `rewrite_label`, `rewrite_left`, `den_equal` |
| (S2), (S3) for revised typings | `weaken_region`, `reindex_region`, `reindex_label` |
| Both directions of value product and sum η | `prod_eta`, `sum_eta`, `prod_equation`, `sum_equation` |

`Agree ν D r s` checks values and whole assertion families at
environments where `D` has a state. Formula annotations agree as
formulas there, with identical levels. Token identity requires more
than equality of the sets denoted by the formulas. An unchanged
inhale needs no extra check. For a changed inhale, total output
requires availability of the target annotation.

The [induction](../../../Silmaril/Proofs/SSA/RefinedConcurrent/Transport.lean)
restricts **both** entry and exit domains by `ceil D`. This handles
label bindings, measured loops and read-only invariants. At a fork,
restricting the retained frame ensures the new child premise implies
the old one and carries the guard. Subtyping adjusts the child's
exit under the same guard. A total subderivation can be translated
to partial mode, including measured recursion and the stronger
thread rules. This is why partial replacement can change inhale
annotations even inside a proof that forgets totality.

For a region, take `D` to be the precondition. For an unframed label,
`rewrite_label` requires all result domains to imply `ceil D`.
For the framed variant, agreement where the frame is inhabited
suffices. For substitutions and η, the total-mode sufficient
condition is `Available r`. By `noInhale_available` it includes
Krishnaswami’s hypothesis. The partial-mode condition is discharged
by `nofun`. The η equivalences preserve the mode and exact effect
in both directions. Either partial premise suffices for the equation.

### Why the limits matter

* `fork_separates` uses the standard heap and thread model. The
  transfer and return formula are empty. The frame says a bit is
  zero. The child observes an empty piece with a unique result at
  zero and two possible results at one. With the constant zero it
  types under both rules. With the variable it types at the same
  effect under decision 43. Under decision 41 alone it is
  underivable at **every** stoup, mode and effect, even with
  `eq-effect`. The environment with bit one is excluded by the
  parent but admitted by the old child premise.
* `total_rewrite_fails` applies in any model. An inhale can supply
  the empty piece precisely when the bit is zero. Replacing a
  constant by the variable preserves its value on the inhabited
  precondition. The global availability test fails at bit one.
  No total typing of the new term exists even with sharing and
  `eq-effect`. `den_equal` still identifies the denotations on
  the admitted environments.

The [negative proofs](../../../Silmaril/Proofs/SSA/RefinedConcurrent/Separate.lean)
track necessary checks through structural rules and existential
weakening. The positive results cover the specified typing rules
without `eq-effect`. They do not parametrize over arbitrary smaller
sets of rules as Krishnaswami’s `CDerOn` does. The equation fragment
inherits the original law schemas and updates the listed congruences
and subtyping rules. It omits the separate later determinism,
uniformity and label meet/existential equation rules. This extension
does not prove general soundness of that fragment or a theorem for
arbitrary typed contexts. `child_hole` covers one enclosing fork.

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
