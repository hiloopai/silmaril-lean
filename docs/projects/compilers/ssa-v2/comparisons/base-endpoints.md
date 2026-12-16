# Base S2 and S7 · Testing equations by their typings

Neel Krishnaswami’s *ssa-v2*, [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md),
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.1, 4.5–4.6 and 6.1,
`notes/lab-assertions-theory.md` §§1.3, 1.8 and
`lean/SSA/Ref/{Equal,Sound}.lean`. These are new syntactic results
for the unchanged base judgment, with `Std.model` and `HeapTypicality.effects`.

## Can another equation proof bypass a missing typing?

**No, even with active read-only invariance and both effect rules.**
Allow arbitrary action contracts and require an empty region axiom table.

| Source claim | [API in `SSA.BasePreservation.Endpoints`][api] |
| --- | --- |
| §4.1, both sides partially typable | [`region`, `label`][proof] recover both derivations at the original stoup. The precondition or label entry assertions are unchanged. |
| What happens to the grades? | [`reg_effect`, `lab_effect`][beta] give an equivalence of partial typings at the **same** grade or label type when the equation is derivable. |
| S7, root β | `reg_beta_iff`, `lab_beta_iff` give an exact test for the equation. Both endpoints need partial typings with no effect promises. This includes fix unfolding and both stoup rules. For the separate arrow rule see [value contractions](base-root-beta.md). |

Sequence every entry and intermediate exit with `Fx.none`. Congruence
then composes both endpoint typings, even when the intermediate label
grades in the equation are arbitrary. Restore the stoup by narrowing.
Effect transfer recovers the original grades if one side had them.
An equation by itself does not promise totality or any particular grade.
Typable endpoints alone need not imply equality for an arbitrary
[parallel rewrite](base-par-beta.md).

## How small can a failure of S2 be?

With all five original `Std.specs` contracts, **one fixed sort suffices**
to test unrestricted weakening. The following are equivalent.

1. All four forms of derivable judgment weaken by every sort.
2. All derivable region equations weaken by `slot` ([`single_sort`][slots]).
3. Only test equations between constant unit-argument labels with
   entry grade `Fx.none`, adding `slot` ([`unit_test`][unit]).

A [slot][defs] holds a value, thread id or lock. A pointer represents
a location. `slot_small` proves that it carries at most one name.
Pure terms pack a product or sum into a product of slots, padding
the inactive branch with zero. The representation preserves nominal
support. [`reindex`][slots] uses an unused variable to carry support
lost by a substitution. It works for individual judgments in any
specification table. Repeated single steps suffice for a product.
[The replacement obstruction](base-escape.md) then excludes failure
on any of the other judgments. `unit_iff` reflects the comparison
by applying both labels to unit and contracting both jumps.

**The universal one-slot test remains open.** These equivalences
quantify over all original contexts. They neither reduce to closed
programs nor assert that adding a bare location is sufficient.
[A failed final replacement](base-coarse-observe.md) is insufficient
as evidence of a failed equation.

## Public client

```lean
import Silmaril.SSA.BasePreservation.Endpoints.Thms
import Silmaril.SSA.BaseStructure.Weakening.Thms

open SSA SSA.Ref SSA.BaseStructure SSA.BasePreservation
open SSA.BasePreservation.Escape (Proven)

-- The same slot and the same equation distinguish the two allocation contracts.
example :
    let j := wk Endpoints.slot (Weakening.equation ℕ)
    Proven j ∧ ¬ Der (Weakening.specs ℕ) (HeapTypicality.effects ℕ) j :=
  ⟨(Standard.stored_weakened ℕ Endpoints.slot).1,
    fun h => Weakening.open_equation_underivable ℕ (Endpoints.base h .loc)⟩

example {Γ : Ctx SSA.Std.sig} {l k : SSA.Std.sig.LTy}
    {L : LTyR (SSA.Std.model ℕ) Γ l} {M : LTyR (SSA.Std.model ℕ) Γ k}
    {t u : RTm (SSA.Std.model ℕ) Γ l (.lab k)}
    (no : ¬ Proven (.lab .part L u (M.set .none))) :
    ¬ Proven (.eqLab L t u M) :=
  fun e => no (Endpoints.label (S := SSA.Std.specs ℕ) (fun _ _ _ _ h => h) e).2

#check Endpoints.unit_test (N := ℕ)
#check Endpoints.lab_beta_iff
```

```sh
mod=Silmaril.SSA.BasePreservation.Endpoints.Thms
lake build --wfail +$mod +Silmaril.SSA.BaseStructure.Weakening.Thms
lake env leanchecker --fresh $mod
```

[api]: ../../../../../Silmaril/SSA/BasePreservation/Endpoints/Thms.lean
[defs]: ../../../../../Silmaril/SSA/BasePreservation/Endpoints/Defs.lean
[proof]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Endpoints/Typing.lean
[beta]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Endpoints/Beta.lean
[slots]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Endpoints/Slots.lean
[unit]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/Endpoints/Unit.lean
