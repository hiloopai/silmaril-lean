module

public import Silmaril.Proofs.Calculi.Forth.Control.Scopes

/-! # Finite successes of compiled expressions -/

public section
namespace Silmaril.Calculi.Forth.Control.Proofs

open Silmaril.Isotope.LambdaSSA (Tm)
open Silmaril.Isotope.LambdaSSA.Semantics (Env)

variable {α Φ W : Type} {rel : Spec α Φ W} {input : Env α} {instr : Instr α Φ W}
  (H : Exact rel input instr)
include H

theorem term_rule (a : Tm Φ) :
    Framed rel (term a) .val (fun vs => Isotope.LambdaSSA.Semantics.Tm.Eval instr (context input vs) a) := by
  induction a <;> intro vs xs s P
  case var =>
    simp only [term, stack H, Stack.apply, Option.some.injEq, exists_eq_left']
    constructor
    · exact fun h => ⟨_, _, .var, h⟩
    · rintro ⟨_, _, h, k⟩; cases h; exact k
  case unit =>
    simp only [term, literal]
    constructor
    · exact fun h => ⟨_, _, .unit, h⟩
    · rintro ⟨_, _, h, k⟩; cases h; exact k
  case op ih =>
    rw [term, seq, ih]
    simp only [invoke H]
    constructor
    · rintro ⟨_, _, h, y, t, k, done⟩; exact ⟨y, t, .op h k, done⟩
    · rintro ⟨y, t, h, done⟩; cases h with | op h k => exact ⟨_, _, h, y, t, k, done⟩
  case inl ih | inr ih =>
    rw [term, seq, ih]
    simp only [stack H, Stack.apply, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨x, t, h, done⟩; first | exact ⟨_, t, .inl h, done⟩ | exact ⟨_, t, .inr h, done⟩
    · rintro ⟨_, _, h, done⟩; cases h; exact ⟨_, _, by assumption, done⟩
  case pair ia ib =>
    unfold Framed at ia ib
    simp only [term, List.append_assoc, seq, ia, ib, stack H, Stack.apply, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨_, _, h, _, _, k, done⟩; exact ⟨_, _, .pair h k, done⟩
    · rintro ⟨_, _, h, done⟩; cases h with | pair h k => exact ⟨_, _, h, _, _, k, done⟩
  case let₁ ia ib =>
    rw [term, seq, ia]
    simp only [bind_one H ib]
    constructor
    · rintro ⟨_, _, h, y, t, k, done⟩; exact ⟨y, t, .let₁ h k, done⟩
    · rintro ⟨y, t, h, done⟩; cases h with | let₁ h k => exact ⟨_, _, h, y, t, k, done⟩
  case let₂ ia ib =>
    rw [term, seq, ia]
    simp only [bind_pair H ib]
    constructor
    · rintro ⟨_, _, h, _, _, rfl, y, t, k, done⟩; exact ⟨y, t, .let₂ h k, done⟩
    · rintro ⟨y, t, h, done⟩; cases h with | let₂ h k => exact ⟨_, _, h, _, _, rfl, y, t, k, done⟩
  case case ia il ir =>
    rw [term, seq, ia]
    simp only [cases_sum H il ir]
    constructor
    · rintro ⟨_, _, h, (⟨_, rfl, y, t, k, done⟩ | ⟨_, rfl, y, t, k, done⟩)⟩
      · exact ⟨y, t, .case_inl h k, done⟩
      · exact ⟨y, t, .case_inr h k, done⟩
    · rintro ⟨y, t, h, done⟩
      cases h with
      | case_inl h k => exact ⟨_, _, h, .inl ⟨_, rfl, y, t, k, done⟩⟩
      | case_inr h k => exact ⟨_, _, h, .inr ⟨_, rfl, y, t, k, done⟩⟩
  case abort ih =>
    rw [term, seq, ih]
    simp [stack H, Stack.apply]
    intro _ _ h; cases h

end Silmaril.Calculi.Forth.Control.Proofs
