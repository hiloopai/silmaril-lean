module

public import Silmaril.Calculi.Forth.Effects.Success.Defs
public import Silmaril.Calculi.Forth.Effects.Thms
import Silmaril.Proofs.Calculi.Forth.Effects.Success.Inversion
import Silmaril.Proofs.Calculi.Forth.Effects.Success.Append

/-! # Exact decomposition of finite successful runs -/

public section

namespace Silmaril.Calculi.Forth.Effects

variable {A N P W : Type} {rules : Rules A N P} {rel : PrimSpec A P W}
variable {n : Nat} {ws : Code A N P} {s t : Store A W}

/-- Structural induction on successes, including recursive calls.
No restriction on the dictionary or primitive relation is required. -/
theorem succeeds_iff_derives : Succeeds rules rel n ws s t ↔ Derives rules rel n ws s t :=
  Proofs.succeedsIff

theorem Succeeds.pos (h : Succeeds rules rel n ws s t) : 0 < n :=
  Proofs.successPos h

theorem Succeeds.one_lt (h : Succeeds rules rel n ws s t) (hne : ws ≠ []) : 1 < n :=
  Proofs.successNonempty h hne

theorem succeeds_nil_iff : Succeeds rules rel n [] s t ↔ n = 1 ∧ t = s :=
  Proofs.nilIff

theorem succeeds_lit_iff {a : A} : Succeeds rules rel n (.lit a :: ws) s t ↔
    ∃ i, Succeeds rules rel i ws ⟨a :: s.stack, s.world⟩ t ∧ n = i + 1 :=
  Proofs.litIff

theorem succeeds_prim_iff {p : P} : Succeeds rules rel n (.prim p :: ws) s t ↔
    ∃ i u, rel p s (.ok u) ∧ Succeeds rules rel i ws u t ∧ n = i + 1 :=
  Proofs.primIff

/-- Both the body and the tail have cost strictly less than n. -/
theorem succeeds_call_iff {x : N} : Succeeds rules rel n (.call x :: ws) s t ↔
    ∃ body i j u, rules.dict x = some body ∧ Succeeds rules rel i body s u ∧
      Succeeds rules rel j ws u t ∧ n = 1 + i + j :=
  Proofs.callIff

theorem succeeds_branch_iff {y z : N} : Succeeds rules rel n (.branch y z :: ws) s t ↔
    ∃ a stack i j u, s.stack = a :: stack ∧
      Succeeds rules rel i [.call (if rules.test a then y else z)] ⟨stack, s.world⟩ u ∧
      Succeeds rules rel j ws u t ∧ n = 1 + i + j :=
  Proofs.branchIff

/-- Resolve the selected call. The overhead counts the branch, the call
and the return from the one-call block. -/
theorem succeeds_branch_body_iff {y z : N} : Succeeds rules rel n (.branch y z :: ws) s t ↔
    ∃ a stack body i j u, s.stack = a :: stack ∧
      rules.dict (if rules.test a then y else z) = some body ∧
      Succeeds rules rel i body ⟨stack, s.world⟩ u ∧ Succeeds rules rel j ws u t ∧
      n = 3 + i + j :=
  Proofs.branchBodyIff

/-- Concatenation omits the first block's halt. Each cost is at most n,
and is strictly less when the other block is nonempty. -/
theorem succeeds_append_iff {xs ys : Code A N P} : Succeeds rules rel n (xs ++ ys) s t ↔
    ∃ i j u, Succeeds rules rel i xs s u ∧ Succeeds rules rel j ys u t ∧ n + 1 = i + j :=
  Proofs.appendIff

end Silmaril.Calculi.Forth.Effects
