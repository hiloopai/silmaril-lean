module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FoldedCursor.Defs

@[expose] public section

/-! # Proofs: the production folded cursor on `FTree` -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FoldedCursor

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding
open Silmaril.Wasm.Text.Core Silmaril.Wasm.Wax.Full.Decompile.Param

theorem list_listOf (xs : List SExp) : Source.list? (listOf xs) = some ⟨xs, rfl⟩ := by
  simp [Source.list?, toList?_listOf, bind, Option.bind]

mutual
theorem folded_node (I : IdCtx) : ∀ (t : FTree), t.Reads I → ∀ f, t.need ≤ f →
    (Source.foldedFuel? f I t.sexp).map Subtype.val = some t.code
  | .node name imms ins kids, ⟨hs, hp, hk⟩, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [FTree.need] at hf; omega⟩
    have hg : FTree.needs kids ≤ g := by simp only [FTree.need] at hf; omega
    have ih := folded_seq I kids hk g hg
    rw [Source.foldedFuel?]
    simp only [FTree.sexp, list_listOf, Option.bind_eq_bind, Option.bind_some]
    split
    any_goals
      rename_i heq
      simp only [List.cons.injEq, Formats.SExp2.atom.injEq, Atom.sym.injEq] at heq
      obtain ⟨rfl, -⟩ := heq
      simp [structuredHead] at hs
    cases hpl : Source.plain? I (.atom (.sym name) :: (imms ++ FTree.sexps kids)) with
    | none => rw [hpl] at hp; cases hp
    | some p =>
      rw [hpl] at hp
      obtain ⟨cons, rest, instr, hsplit, hsound⟩ := p
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      have hc : cons = .atom (.sym name) :: imms := by
        rw [← List.cons_append] at hsplit
        exact (List.append_cancel_right hsplit).symm
      subst hc
      obtain ⟨⟨v, pv⟩, hv, hvv⟩ := Option.map_eq_some_iff.mp ih
      simp only [Option.bind_some]
      rw [hv]
      simp only [Option.bind_some, FTree.code]
      change some (v ++ [instr]) = _
      rw [show v = FTree.codes kids from hvv]

theorem folded_seq (I : IdCtx) : ∀ (ts : List FTree), FTree.ReadsAll I ts → ∀ f,
    FTree.needs ts ≤ f →
    (Source.exprFuel? f I (FTree.sexps ts)).map Subtype.val = some (FTree.codes ts)
  | [], _, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [FTree.needs] at hf; omega⟩
    rw [FTree.sexps, Source.exprFuel?]
    rfl
  | t :: ts, ⟨ht, hts⟩, f, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [FTree.needs] at hf; omega⟩
    have h1 : t.need ≤ g := by simp only [FTree.needs] at hf; omega
    have h2 : FTree.needs ts ≤ g := by simp only [FTree.needs] at hf; omega
    have iht := folded_node I t ht g h1
    have ihs := folded_seq I ts hts g h2
    obtain ⟨a, b, hab⟩ : ∃ a b, t.sexp = .cons a b := by
      cases t; exact ⟨_, _, rfl⟩
    obtain ⟨⟨v, pv⟩, hv, hvv⟩ := Option.map_eq_some_iff.mp iht
    obtain ⟨⟨w, pw⟩, hw, hww⟩ := Option.map_eq_some_iff.mp ihs
    rw [FTree.sexps, Source.exprFuel?]
    · simp only [hv, hw, Option.bind_eq_bind, Option.bind_some, FTree.codes]
      change some (v ++ w) = _
      rw [show v = t.code from hvv, show w = FTree.codes ts from hww]
    · intro x hx
      rw [hab] at hx
      cases hx
end

/-! ## Fuel: `Source.expr?`'s own budget suffices -/

/-- The budget step of `Source.expr?`. -/
abbrev budget (n : Nat) (x : SExp) : Nat := n + syntaxNodes x + 1

theorem foldl_budget_add (a k : Nat) : ∀ xs : List SExp,
    xs.foldl budget (a + k) = xs.foldl budget a + k
  | [] => rfl
  | x :: xs => by
    simp only [List.foldl_cons]
    rw [show budget (a + k) x = budget a x + k by simp only [budget]; omega]
    exact foldl_budget_add _ k xs

theorem syntaxNodes_listOf : ∀ xs : List SExp, syntaxNodes (listOf xs) = xs.foldl budget 1
  | [] => rfl
  | x :: xs => by
    rw [listOf_cons, syntaxNodes, syntaxNodes_listOf xs, List.foldl_cons,
      show budget 1 x = 1 + (syntaxNodes x + 1) by simp only [budget]; omega, foldl_budget_add]
    omega

theorem foldl_budget_append (ys zs : List SExp) :
    zs.foldl budget 1 ≤ (ys ++ zs).foldl budget 1 := by
  rw [List.foldl_append]
  obtain ⟨d, hd⟩ : ∃ d, ys.foldl budget 1 = 1 + d := by
    have : 1 ≤ ys.foldl budget 1 := by
      have := foldl_budget_add 0 1 ys
      simp only [Nat.zero_add] at this
      omega
    exact ⟨_, (Nat.add_sub_cancel' this).symm⟩
  rw [hd, foldl_budget_add]
  omega

mutual
theorem need_le : ∀ t : FTree, t.need + 1 ≤ syntaxNodes t.sexp
  | .node name imms ins kids => by
    have h := needs_le kids
    have h2 := foldl_budget_append imms (FTree.sexps kids)
    rw [FTree.sexp, syntaxNodes_listOf, List.foldl_cons,
      show budget 1 (.atom (.sym name)) = 1 + 2 by rfl, foldl_budget_add]
    simp only [FTree.need]
    omega

theorem needs_le : ∀ ts : List FTree, FTree.needs ts ≤ (FTree.sexps ts).foldl budget 1
  | [] => le_refl _
  | t :: ts => by
    have h1 := need_le t
    have h2 := needs_le ts
    rw [FTree.sexps, List.foldl_cons,
      show budget 1 t.sexp = 1 + (syntaxNodes t.sexp + 1) by simp only [budget]; omega,
      foldl_budget_add]
    simp only [FTree.needs]
    omega
end

/-- **The folded cursor, at `Source.expr?`'s own budget.** -/
theorem expr_sexps (I : IdCtx) (ts : List FTree) (h : FTree.ReadsAll I ts) :
    (Source.expr? I (FTree.sexps ts)).map Subtype.val = some (FTree.codes ts) := by
  unfold Source.expr?
  exact folded_seq I ts h _ (needs_le ts)

/-! ## Fixtures, through the generic cursor -/

theorem nested_reads : FTree.ReadsAll foldedCtx [foldedNested] := by
  simp only [FTree.ReadsAll, FTree.Reads, foldedNested, foldedGet, foldedConst]
  repeat' constructor

theorem call_reads : FTree.ReadsAll foldedCtx [foldedCall] := by
  simp only [FTree.ReadsAll, FTree.Reads, foldedCall, foldedGet, foldedConst]
  repeat' constructor

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FoldedCursor
