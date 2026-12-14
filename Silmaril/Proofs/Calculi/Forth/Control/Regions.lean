module

public import Silmaril.Proofs.Calculi.Forth.Control.Terms
public import Silmaril.Proofs.Calculi.Forth.Control.Loop

/-! # Regions and the open, single-argument and multi-entry interfaces -/

public section
namespace Silmaril.Calculi.Forth.Control.Proofs

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA (Tm Region)
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
local notation "Eval" => Isotope.LambdaSSA.Semantics.Region.Eval

variable {α Φ W : Type} {rel : Spec α Φ W}
  {input : Env α} {instr : Instr α Φ W} {n : Nat} {x : Value α}
  {xs : List (Cell α)} {s : W} {out : Store α W} (H : Exact rel input instr)
include H

theorem correct (r : Region Φ) : Correct rel input instr r := by
  induction r <;> intro vs xs s P
  case br k a =>
    rw [region, seq, term_rule H a]
    simp only [stack H, Stack.apply, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨x, t, h, done⟩; exact ⟨(k, x), t, .br h, done⟩
    · rintro ⟨⟨_, _⟩, _, h, done⟩; cases h with | br h => exact ⟨_, _, h, done⟩
  case let₁ a r ih =>
    rw [region, seq, term_rule H a]
    simp only [bind_one H ih]
    constructor
    · rintro ⟨_, _, h, z, t, k, done⟩; exact ⟨z, t, .let₁ h k, done⟩
    · rintro ⟨z, t, h, done⟩; cases h with | let₁ h k => exact ⟨_, _, h, z, t, k, done⟩
  case let₂ a r ih =>
    rw [region, seq, term_rule H a]
    simp only [bind_pair H ih]
    constructor
    · rintro ⟨_, _, h, _, _, rfl, z, t, k, done⟩; exact ⟨z, t, .let₂ h k, done⟩
    · rintro ⟨z, t, h, done⟩; cases h with | let₂ h k => exact ⟨_, _, h, _, _, rfl, z, t, k, done⟩
  case case a l r il ir =>
    rw [region, seq, term_rule H a]
    simp only [cases_sum H il ir]
    constructor
    · rintro ⟨_, _, h, (⟨_, rfl, z, t, k, done⟩ | ⟨_, rfl, z, t, k, done⟩)⟩
      · exact ⟨z, t, .case_inl h k, done⟩
      · exact ⟨z, t, .case_inr h k, done⟩
    · rintro ⟨z, t, h, done⟩
      cases h with
      | case_inl h k => exact ⟨_, _, h, .inl ⟨_, rfl, z, t, k, done⟩⟩
      | case_inr h k => exact ⟨_, _, h, .inr ⟨_, rfl, z, t, k, done⟩⟩
  case cfg ie ib =>
    rw [region, seq, ie]
    simp only [tag, loop_rule H ib]
    constructor
    · rintro ⟨_, _, h, z, t, k, done⟩; exact ⟨z, t, .cfg h k, done⟩
    · rintro ⟨z, t, h, done⟩; cases h with | cfg h k => exact ⟨(_, _), _, h, z, t, k, done⟩

theorem term_iff (a : Tm Φ) :
    Run rel (openCode (term a)) ⟨xs, s⟩ out ↔
      ∃ y t, Isotope.LambdaSSA.Semantics.Tm.Eval instr input a s y t ∧ out = ⟨.val y :: xs, t⟩ :=
  run_iff.trans (opening H (term_rule H a))

theorem region_iff (r : Region Φ) :
    Run rel (openCode (region r)) ⟨xs, s⟩ out ↔
      ∃ k y t, Eval instr input r s k y t ∧ out = ⟨.jump k y :: xs, t⟩ := by
  rw [run_iff, opening H (correct H r), Prod.exists]
  rfl

theorem entry_iff (r : Region Φ) :
    Run rel (entry r) ⟨.val x :: xs, s⟩ out ↔
      ∃ k y t, Eval instr (extend input x) r s k y t ∧ out = ⟨.jump k y :: xs, t⟩ := by
  rw [run_iff]
  simp only [entry, openCode, seq, literal, stack H, Stack.apply, Option.some.injEq, exists_eq_left',
    bind_one H (correct H r), Prod.exists, tag, context]

theorem compile_iff (a : Fin n → Region Φ) (i : Fin n) :
    Run rel (compile a) ⟨.jump i.val x :: xs, s⟩ out ↔
      ∃ k y t, Eval instr (extend input x) (a i) s k y t ∧ out = ⟨.jump k y :: xs, t⟩ := by
  rw [run_iff]
  simp only [compile, openCode, seq, literal, stack H, Stack.apply, Option.some.injEq, exists_eq_left',
    routed H (fun j => correct H (a j)) i, Prod.exists, tag, context]

end Silmaril.Calculi.Forth.Control.Proofs
