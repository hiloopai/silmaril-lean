module

public import Silmaril.ProofFormats.TLA.Integer.ExactHave.Examples
public import Silmaril.ProofFormats.TLA.Integer.MixedHave.Fixtures
public meta import Silmaril.ProofFormats.TLA.Integer.ExactHave.Examples
public meta import Silmaril.ProofFormats.TLA.Integer.MixedHave.Fixtures
import all Silmaril.Logic.Temporal.TLA.Resolution.Names

/-! # Unnamed and named `HAVE` cuts in one proof, under one composed policy (opt-in)

No single earlier policy reads both kinds of plain continuation: `LeafPolicy.had` reads plain
`BY` where an unnamed `HAVE` formula is in scope but keeps a named step's formula as an ordinary
`Origin.step` and retains no `USE`d fact, and `LeafPolicy.namedHad` reads plain `BY` only where
a named `HAVE` formula is in scope. Their composition `LeafPolicy.had.or .namedHad`
(`LeafScope.LeafPolicy.or`) reads exactly the leaves one of them reads
(`LeafScope.reads_or`, `LeafScope.reads_had_or_namedHad`) and retains exactly the `USE`d facts
one of them retains (`LeafScope.retained_or`). With `exactHave := true` an unnamed `HAVE` gets
the reference's exact obligation (`Steps.Tree.exactHave`), and a named one gets
`Steps.Tree.namedHad`. Nothing else changes: the adapter, the trees and the earlier policies
are those of `ExactHave.Examples` and `NamedHave.Plain.Examples`.

**Consecutive cuts** (`consecutive`). Two steps of the same block, each closed by a `HAVE` cut:

```
<1>1. x < y => flag
  <2> HAVE x + 1 <= y /\ ~flag
  <2> QED BY Gap!Upper, Width, Small
<1>2. x < y => flag
  <2>h. HAVE x + 1 <= y /\ ~flag
  <2> USE <2>h
  <2> QED BY Gap!Upper, Width, Small
<1> QED BY ONLY <1>1, Gap!Lower
```

The first plain leaf uses the unnamed formula, which is visible after an unnamed step; the second
uses the named formula, which is hidden after a named step and made visible by `USE <2>h`
(tlapm `f0757214`, `Proof.Simplify` `Have`, `Proof.Gen.prove_assertion` and `gen_step`). Every
earlier policy refuses one of the two leaves. The composed policy reads both, and the five
leaves have exactly the obligations of `ExactHave.Examples`' three leaves (implicit proof,
continuation, implicit proof, continuation, `QED`), so that evidence is transferred
(`consecutive_obligations`, `consecutive_gap`). `<1>2` is a second, independently checked proof
of the asserted step: the cut rule requires its leaves although `QED` cites `<1>1` only.

**Genuine dependence.** Each continuation's obligation is the invalid `absent` obligation of
`NamedHave.Plain.Examples` plus exactly one fact: the unnamed formula (`Origin.had`) in the
first, the named formula (`Origin.namedHad 2 "h"`) in the second
(`consecutive_dependence`). Without it the leaf is refuted in Lean: `BY ONLY` in the first
(`onlyUnnamed_invalid`), no `USE` (`unused_invalid`), `USE` then `HIDE` (`hidden_invalid`) or
`USE` then `BY ONLY` (`usedOnly_invalid`) in the second. A labelled ordinary step in the
named block is not retained by plain `BY` either (`labelled_invalid`), and a `USE`d ordinary
step or module assumption is refused (`Error.selection`), not weakened.

**Nested cuts** (`nested`). The unnamed cut inside a step of the named cut's continuation:

```
<1>1. x < y => flag
  <2>h. HAVE x + 1 <= y /\ ~flag
  <2>1. x < y => flag
    <3> HAVE x + 1 <= y /\ ~flag
    <3> QED BY Gap!Upper, Width, Small
  <2> USE <2>h
  <2> QED BY Gap!Upper, Width, Small
<1> QED BY ONLY <1>1, Gap!Lower
```

The named formula is in scope at `<3> QED` but not usable (no citation, and the `USE` comes after
the step); the unnamed one is not in scope at `<2> QED`. The same evidence certifies it
(`nested_gap`). A `USE <2>h` before `<2>1` reaches its proof, as in tlapm. Because
`LeafPolicy.namedHad` reads plain `BY` in every scope with a named `HAVE` formula, it already
reads this nesting with the same obligations; the composed policy is needed when an unnamed
cut's plain continuation is outside every named `HAVE` block, as in `consecutive`.

`tests/semantics/tla-have-scope/check.py` prints pinned tlapm's obligations for a mirror of each
source here and compares the visible facts of every leaf with the selections in `MixedHave.Fixtures`.
-/

namespace Silmaril.ProofFormats.TLA.Integer.MixedHave.Examples

open Silmaril.Logic.Temporal.TLA
open Smt.Integer Smt.Integer.Leaf DataElab.Tagged
open Integer.NamedHave.Plain.Examples (evidenceOf)

universe u

/-- The leaves of `ExactHave.Examples` whose obligations the mixed proofs repeat. -/
@[expose] public def exactJ : Scoped := ExactHave.Examples.justificationLeaf
@[expose] public def exactC : Scoped := ExactHave.Examples.continuationLeaf
@[expose] public def exactQ : Scoped := ExactHave.Examples.qedLeaf

/-- Evidence for a list drawn from those three leaves. -/
@[expose] public noncomputable def reused (leaves : List Scoped)
    (drawn : ∀ leaf ∈ leaves, leaf = exactJ ∨ leaf = exactC ∨ leaf = exactQ) :
    ∀ leaf ∈ leaves, Steps.ScopedEvidence leaf := fun leaf member =>
  ExactHave.Examples.evidence leaf (by
    rw [ExactHave.Examples.scoped_eq]
    rcases drawn leaf member with rfl | rfl | rfl <;> simp [exactJ, exactC, exactQ])

/-- Both mixed proofs draw their five leaves from those three. -/
public theorem drawn {a b c d e : Scoped} (ha : a = exactJ ∨ a = exactC ∨ a = exactQ)
    (hb : b = exactJ ∨ b = exactC ∨ b = exactQ) (hc : c = exactJ ∨ c = exactC ∨ c = exactQ)
    (hd : d = exactJ ∨ d = exactC ∨ d = exactQ) (he : e = exactJ ∨ e = exactC ∨ e = exactQ) :
    ∀ leaf ∈ [a, b, c, d, e], leaf = exactJ ∨ leaf = exactC ∨ leaf = exactQ := by
  intro leaf member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- The five leaves have the obligations of `ExactHave.Examples`' implicit proof, continuation,
implicit proof, continuation and `QED`. -/
public theorem consecutive_obligations :
    consecutive.scoped.map (·.obligation) =
      [exactJ, exactC, exactJ, exactC, exactQ].map (·.obligation) := by
  rfl

/-- The parsed mixed proof, certified by the transferred evidence. -/
public theorem consecutive_gap (policy : Policy.{u}) : consecutive.Valid policy :=
  Steps.Proof.valid_of_scopedEvidence
    (evidenceOf consecutive_obligations (reused _ (drawn (.inl rfl) (.inr (.inl rfl))
      (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl))))) policy

/-- Without `exactHave` the unnamed step keeps the stronger cut, whose implicit proof is
`ExactHave.Examples`' refuted `stronger` leaf. -/
example : (Profile.toProofWith haves consecutiveResolved).toOption.map
    (·.scoped.head?.map (·.obligation)) =
    some (some ExactHave.Examples.strongerJustification.obligation) := by
  rfl

public theorem nested_obligations :
    nested.scoped.map (·.obligation) =
      [exactJ, exactJ, exactC, exactC, exactQ].map (·.obligation) := by
  rfl

public theorem nested_gap (policy : Policy.{u}) : nested.Valid policy :=
  Steps.Proof.valid_of_scopedEvidence
    (evidenceOf nested_obligations (reused _ (drawn (.inl rfl) (.inl rfl)
      (.inr (.inl rfl)) (.inr (.inl rfl)) (.inr (.inr rfl))))) policy

end Silmaril.ProofFormats.TLA.Integer.MixedHave.Examples
