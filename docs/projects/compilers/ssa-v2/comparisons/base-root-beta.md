# Base S7 · Value and projection β with active invariance

Neel Krishnaswami’s *ssa-v2*, [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md),
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.5 and 6.1,
`notes/lab-assertions-theory.md` §§1.6–1.8 and 8.3, and
`lean/SSA/Ref/{Beta,Sound}.lean`. These are new proofs.

**At the root, none of the five value contractions needs the note’s
restriction on read-only invariance.** Neither does either direction
of projecting a label pair. Take the standard model and
`HeapTypicality.effects`. These root proofs work for any specification
and equation table on that model. They retain the mode, precondition,
all label entries and effects. No rule is excluded.

| S7 question | [Public API in `SSA.BasePreservation.RootBeta`][api] |
| --- | --- |
| Value let, pair elimination, left and right injection, jump to lambda | **Forward** typing and equation by [`ValueStep.contract`][reg]. [`apply_lam`][arr] also specializes a label typing directly. |
| Reverse of each value rule | **False** for refined syntax. [`Test.step`, `total`, `no_typing`][test] exhibit all five redexes with one common contractum. No mode, exit, specification or effect algebra types a redex at an inhabited input. |
| First or second projection of a label pair | **Both directions**, with the equation. [`pair_iff`][pair] inverts a pair at exact grades. [`project`, `expand`][proj] require no typing of the discarded component. |
| Value contraction through base parallel nodes | With `Std.specs` and its empty equation table, [`InParallel.retype`, `tree`, `substitute`][par] handle disjoint changes through either thread and the continuation, recursively. **Reverse fails** on either side for each of the five steps, even though both spellings pass `RTm.Thr` (`Test.beside`). |

## How the proofs keep the effects

For a jump, follow the lambda typing through label subtyping,
alternative entries, hidden variables, framing and effect changes.
First derive the specialized body at the same mode with no effect
promise. Arrow β then supplies the equation needed to transfer the
effect of the jump. At an outer `roInv`, the inner proof already
retains its read-only grade, so the same invariant applies.

At an effect change on a pair, project the *newly graded* pair.
The two projection equations at the old grades allow transfer back
to each component. For expansion, [factor a constant top label](base-stoup-expansion.md)
to find a legal entry for the unused component.

[The five tests][defs] bind a known left bit in five ways. They reuse
the observation of [`Expansion.Value`](base-stoup-expansion.md).
After substitution its answer is unique. In the open body the test
also admits a right answer when the bit is right. Functionality is
required in **every** environment. A precondition that selects left
cannot repair that premise.

## Scope

A [parallel head](base-par-beta.md) forces partial mode and the
empty set of effect promises on inhabited inputs. This handles
effect transfer without invoking a parallel equation. Tree identity
preserves the semantic thread premise. The pass descends only
through `par`. Its leaves may contract value steps in arbitrary
refined terms. It does not claim a syntactic equation for the
composite or unrestricted lifting under other enclosing terms.

The [stoup counterexamples](base-invariant.md),
[embedded positive theorem](base-total-exits.md), and
[regular contextual and fix contractions](base-contextual-beta.md)
have separate hypotheses. The value counterexamples use ghosts.

## Public client

```lean
import Silmaril.SSA.BasePreservation.RootBeta.Thms

open SSA SSA.Ref SSA.BaseStructure SSA.BasePreservation
open SSA.BasePreservation.Escape (Proven)

-- The selected label requires read-only invariance.
example {k : SSA.Std.sig.LTy} (u : RTm (SSA.Std.model ℕ) [] Invariant.finish (.lab k)) :
    let t := (Invariant.entry ℕ).ssubst (Invariant.dispose ℕ)
    let M := LTyR.arr Invariant.loc (Invariant.cell ℕ) Fx.detNb
    Proven (.lab .tot (Invariant.emptyExit ℕ) (.fst (.pair t u)) M) ∧
      ¬ On (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ) Standard.NoInv
        (.lab .tot (Invariant.emptyExit ℕ) t M) := by
  intro t M
  exact ⟨(RootBeta.expand (.fst t u) trivial Invariant.substituted_label).1,
    Invariant.label_needs_invariance (N := ℕ) (Γ := []) () .tot .detNb⟩

-- Contract a jump in the right thread. The other two components are arbitrary.
example {Γ : Ctx SSA.Std.sig} {A B C : SSA.Std.sig.Ty} {l : SSA.Std.sig.LTy}
    (x : RTm (SSA.Std.model ℕ) Γ (.arr A) .reg)
    (r : RTm (SSA.Std.model ℕ) (C :: Γ) (.arr B) .reg) (v : Tm SSA.Std.sig .pure Γ C)
    (t : RTm (SSA.Std.model ℕ) (B :: A :: Γ) l .reg)
    {m : Mode} {L : LTyR (SSA.Std.model ℕ) Γ l} {P : Assn (SSA.Std.model ℕ) Γ} {ε : Fx}
    (d : Proven (.reg m L (.par x (.app (.lam r) v) t) P ε)) :
    Proven (.reg m L (.par x (r.subst₁ v) t) P ε) :=
  (RootBeta.InParallel.par (.same x) (.step (.arrow r v)) (.same t)).retype d

#check RootBeta.ValueStep.contract
#check RootBeta.Test.step (N := ℕ) .pair
#check RootBeta.Test.beside (N := ℕ) true .arrow
```

```sh
mod=Silmaril.SSA.BasePreservation.RootBeta.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
```

[api]: ../../../../../Silmaril/SSA/BasePreservation/RootBeta/Thms.lean
[defs]: ../../../../../Silmaril/SSA/BasePreservation/RootBeta/Defs.lean
[reg]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/RootBeta/Region.lean
[arr]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/RootBeta/Arrow.lean
[pair]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/RootBeta/Pair.lean
[proj]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/RootBeta/Projection.lean
[test]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/RootBeta/Reverse.lean
[par]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/RootBeta/Parallel.lean
