# Base S7 · Opening a sequential value binder

**Neel Krishnaswami**, *ssa-v2*, [notice][notice], revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4, 6.1 (S3 and S7),
`notes/lab-assertions-theory.md` §§1.8, 8.3 and
`lean/SSA/Ref/{Beta,Sound}.lean`. These are new results for the pinned base rules.

**All five root value β rules preserve sequential λ_lab typings in
both directions, even in total mode.** Keep the precondition, exit and
all effect promises. The derivation may use active read-only invariance,
both effect changes and replacement. There is no requirement that the
body comes from a [syntactic section](base-bind-beta.md).

| Source question | [API in `SSA.BasePreservation.ValueExpansion`][api] |
| --- | --- |
| S7, let, pair elimination, either injection and jump to lambda | [`expand`, `typing_iff`][root] take an embedded redex. Only the reduct needs a typing for expansion. The equation follows as well. `left` and `right` even admit an arbitrary refined inactive branch. |
| S7, value `rewrite` | [`change_arg`][rewrite] derives the other exact typing and equation in either direction. [`arguments`][args] changes the whole tuple. Agreement is needed only where the precondition admits some heap. |
| S3, reversing an instance of substitution | [`graph`, `one`, `two`][graph] recover the embedded body on inputs where evaluating the actuals recovers the formal environment. |
| Framing with different arguments | [`frame_reg`, `frame_lab`][frame] recheck an entire regular typing when the arguments agree on the **frame**. Keep every effect and frame all exits and entries. |

The first three rows fix the five original `Std.specs`, empty equation
table and `HeapTypicality.effects`. Only the last row requires a
regular source proof, excluding `roInv` and both effect transfers.
It allows arbitrary base action contracts and equation tables.

## How the graph is used

[Regularize][tight] the substituted program for a typing with no
effect promises. Recheck the other spelling with a frame that admits
only the empty heap, only on enabled environments. The induction
includes fresh allocation and the variant of a total loop. Remove
the frame. The two partial typings now justify the primitive rewrite
equation, so transfer restores the entire grade. Change one argument
at a time to implement simultaneous rewriting.

When undoing a substitution, the semantic graph condition implies
[local support preservation](base-address-test.md). This yields a
typing in the larger context. Simultaneous rewriting recovers the
original syntax of the formal body. This argument does not presume
unrestricted weakening by an arbitrary new name.

## Limits

For refined programs, [unrestricted expansion fails](base-root-beta.md)
even at a single value binder. A ghost witness can be functional after
substitution and nonfunctional elsewhere. A syntactic section still
works for such bodies when it reindexes the entire instruction.
[Parallel rewriting](base-par-beta.md) already transports typings for
embedded equations in either thread or the continuation. Composite
equational congruence fails in the base rules.

## Public client

```lean
import Silmaril.SSA.BasePreservation.ValueExpansion.Thms

open SSA SSA.Ref SSA.Std SSA.Conservativity.Sequential
open SSA.BasePreservation SSA.BasePreservation.Escape

-- The closed actual is a constant. The open body jumps with its variable.
example (G : Assn (model ℕ) []) :
    let B : sig.Ty := .sum .unit .unit
    let v : Tm sig .pure [] B := .inl .unit
    let u : Reg sig [B] (.arr B) := .app .stoup (.var .z)
    let L : LTyR (model ℕ) [] (.arr B) := .arr B .top .one
    let X := ((L.and G).star .emp).seq .one
    let P := (Assn.top.and G).star .emp
    Proven (.reg .tot X (embed (model ℕ) (.let_ v u)) P (Fx.one.both .one)) := by
  intro B v u L X P
  have d : Proven (.reg .tot L ((embed (model ℕ) u).subst₁ v) .top Fx.one) := by
    simp only [u, L, embed, RTm.subst₁, RTm.subst]
    exact .app .stoup _ (Fx.le_refl _)
  have h := d.roInv trivial G .emp Fx.one
  exact (ValueExpansion.expand (N := ℕ) (u := .let_ v u) (.value (.let_ v _) (by trivial)) h).1

#check ValueExpansion.arguments
#check ValueExpansion.graph
#check ValueExpansion.typing_iff
```

```sh
mod=Silmaril.SSA.BasePreservation.ValueExpansion.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
make check CHECK_TARGETS="+$mod"
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../../Silmaril/SSA/BasePreservation/ValueExpansion/Thms.lean
[root]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/ValueExpansion/Root.lean
[frame]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/ValueExpansion/Frame.lean
[rewrite]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/ValueExpansion/Rewrite.lean
[args]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/ValueExpansion/Arguments.lean
[graph]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/ValueExpansion/Graph.lean
[tight]: base-total-exits.md
