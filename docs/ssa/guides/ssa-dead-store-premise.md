# Why havoc at one input cannot justify deleting a store

**Neel Krishnaswami** gives this counterexample and corrects the rule in
*ssa-v2*, `notes/lab-assertions-proof.md` §1.9, lines 284–292, and
`notes/lab-assertions.md` §4.11 and §9 item 12. See the
[attribution and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md)
for revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
The [encoding](../../../Silmaril/SSA/DeadStorePremise/Defs.lean),
[Lean theorems](../../../Silmaril/SSA/DeadStorePremise/Thms.lean)
and [proofs](../../../Silmaril/Proofs/SSA/DeadStorePremise) are new.
The sequential syntax, rules and standard heap semantics are unchanged.

## The lost exit

Let `r` read the cell at `l`, save its value and write zero back.
It can always jump to the first label. It can also jump to the second
if the saved value was zero. Both labels receive unit and own the
restored cell. The choice uses the original ghost `inhale` at type
`1 + 1` with assertion `(bit = left ∨ saved = 0) ∧ emp`.

Fix a whole heap `w` with an allocated cell at `l`. In **every** entry
below the final heap is `w[l := 0]`. The table lists all possible labels.

| Initial contents | `r` | `havoc (l ↦ −); r` | `write(l, 1); r` |
| --- | --- | --- | --- |
| Numeric zero | first, second | first, second | first |
| Any other value, including a pointer | first | first, second | first |

At zero, havoc adds no outcome. Refilling with zero already attains
both, so agreement with havoc tells us nothing about whether another
refill **loses** an outcome. Writing one loses the second label with
the very same final heap. Writing zero back inside `r` is essential
to this example because the final heap is part of the observation.

## Which premise fails

The withdrawn rule allowed any `P` entailing `l ↦ − ∗ ⊤`, with the
equation between `r` and `havoc (l ↦ −); r` required only at `P`.
Take `P = l ↦ 0 ∗ F`. For each satisfying input and **each fixed
external frame**, the two computations have equal outcomes. Both
satisfy the exit contract, as does the written region. When `P` has
a witness, the proposed conclusion fails already with the empty
external frame. An unsatisfiable input cannot witness disagreement.

The [corrected rule](../../../Silmaril/SSA/RuleCorrespondence/Derived.lean)
(`SSA.RuleCorrespondence.dead_store`) requires the equation at
`l ↦ − ∗ F`. This includes the input after the write. Keep the same
heap satisfying `F` and replace the owned zero by one. The middle and
left columns now differ. Thus this example does not meet the corrected
premise.

## Public API and proof scope

Import `Silmaril.SSA.DeadStorePremise.Thms`. The namespace is
`SSA.DeadStorePremise`. The name type is infinite with decidable equality.

| Theorems | What they check |
| --- | --- |
| `counterexample`, `old_premise`, `typings` | The entailment, full semantic equation at zero, safety of all three regions for arbitrary contents and failure of the proposed equation. |
| `framed` | The same comparison at `l ↦ 0 ∗ F` for every inhabited such input, including failure of agreement at `l ↦ − ∗ F` for the corrected premise. |
| `region_out`, `havocked_out`, `written_out` | Exact sets of restricted outcomes, absence of faults and absence of divergence. |
| `first_mem`, `second_iff`, `lost_exit` | Membership tests and the missing outcome `Res.mk ∅ (second, w)` at zero. |
| `havoc_iff`, `store_iff` | Necessary and sufficient conditions on the initial value for each equality of whole-heap outcomes in this example. |
| `not_derivable` | Soundness rules out a derivation of the old conclusion with `Std.specs` for any effect algebra. |

The premise is proved as `Ref.EqReg`, the meaning of the equation in
`lean/SSA/Ref/Judge.lean`. This includes both partial typings and
fixed-frame agreement. We make no claim of a syntactic `Ref.Der` of
the premise. The counterexample refutes the implication between
**valid** equations. It uses a ghost in the continuation and makes
no claim about deterministic, ghost-free continuations.

The [havoc calculation](../../../Silmaril/Proofs/SSA/DeadStorePremise/Havoc.lean)
uses `RTm.den_havoc` and `Machine.OutIs.bind` from the sequential
semantics. Exhaling removes just the owned cell. Inhaling may introduce
a bound name in a pointer value. The
[refill proof](../../../Silmaril/Proofs/SSA/DeadStorePremise/Refill.lean)
shows that the target address is public, the remainder of the heap is
preserved and any private pointer disappears from the restricted result
after restoration. No assumption limits havoc to numeric values.

## Reproduce

Save the following as `DeadStorePremiseClient.lean` in the project root.
The second example keeps a pointer to the target in a different cell.

```lean
module

import Silmaril.SSA.DeadStorePremise.Thms

open SSA SSA.Ref SSA.Std SSA.Nom SSA.DeadStorePremise

example : EqReg (exits ℕ) (region ℕ) (havocked ℕ) (cell ℕ 0) ∧
    ¬ EqReg (exits ℕ) (written ℕ) (region ℕ) (cell ℕ 0) :=
  ⟨old_premise, counterexample.2.2.2⟩

-- The next cell points back to the target. Compare the entire two-cell heap.
example (γ : (model ℕ).env Context) (l : ℕ) (hl : (model ℕ).val addr γ = l) :
    let w := (Heap.single (l + 1) (.name l)).set l (.num 0)
    let o := Res.mk ∅ (second, w)
    (model ℕ).M.ExitsTo ((region ℕ).den γ) w o ∧
    (model ℕ).M.ExitsTo ((havocked ℕ).den γ) w o ∧
    ¬ (model ℕ).M.ExitsTo ((written ℕ).den γ) w o :=
  lost_exit hl (by simp [Heap.set_val])

#print axioms SSA.DeadStorePremise.counterexample
#print axioms SSA.DeadStorePremise.framed
```

```sh
lake build --wfail +Silmaril.SSA.DeadStorePremise.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true DeadStorePremiseClient.lean
lake env leanchecker --fresh Silmaril.SSA.DeadStorePremise.Thms
make check CHECK_TARGETS=+Silmaril.SSA.DeadStorePremise.Thms
```
