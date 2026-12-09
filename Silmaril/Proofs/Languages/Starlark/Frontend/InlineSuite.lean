module

public import Silmaril.Languages.Starlark.Frontend.InlineSuite.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend.InlineSuite

open Silmaril.Languages.Starlark.Frontend
open Silmaril.Languages.Starlark.Frontend.InlineSuite

private theorem lineTail_iff (input rest : List Token) : EndsLine input rest ↔ lineTail input = some rest := by
  constructor
  · intro h
    cases h with
    | empty => rfl
    | newline h | eof h => simp [lineTail, h]
  · cases input with
    | nil => simp [lineTail]; rintro rfl; exact .empty
    | cons token suffix =>
      cases h : token.kind <;> simp [lineTail, h] <;> rintro rfl
      · exact .newline h
      · exact .eof h

private theorem missing_iff (input : List Token) : (¬ ∃ tail, EndsLine input tail) ↔ lineTail input = none := by
  simp only [lineTail_iff]
  cases lineTail input <;> simp

private theorem semi_not_line {token : Token} (h : token.kind = .symbol ";") (rest : List Token) :
    lineTail (token :: rest) = none := by simp [lineTail, h]

theorem advances_iff (input : List Token) (out : Except Diagnostic Boundary) :
    Advances input out ↔ boundary input = out := by
  constructor
  · intro h
    cases h with
    | line h =>
      cases h with
      | empty => rfl
      | newline h | eof h => simp [boundary, lineTail, h]
    | trailing semi h => simp [boundary, semi, (lineTail_iff _ _).mp h]
    | more semi notSemi h => simp [boundary, semi, (missing_iff _).mp h, startsSeparator, notSemi]
    | emptySegment semi nextSemi => simp [boundary, semi, startsSeparator, semi_not_line nextSemi, nextSemi]
    | expected notSemi h => simp [boundary, notSemi, (missing_iff _).mp h]
  · rintro rfl
    cases input with
    | nil => exact .line .empty
    | cons token rest =>
      by_cases semi : token.kind = .symbol ";"
      · simp only [boundary, semi, ite_true]
        cases h : lineTail rest with
        | some tail => exact .trailing semi ((lineTail_iff _ _).mpr h)
        | none =>
          cases rest with
          | nil => simp [lineTail] at h
          | cons next rest =>
            by_cases nextSemi : next.kind = .symbol ";"
            · simpa [startsSeparator, nextSemi] using (Advances.emptySegment (rest := rest) semi nextSemi)
            · simpa [startsSeparator, nextSemi] using (Advances.more semi nextSemi ((missing_iff _).mpr h))
      · simp only [boundary, semi, ite_false]
        cases h : lineTail (token :: rest) with
        | none => exact .expected semi ((missing_iff _).mpr h)
        | some tail => exact .line ((lineTail_iff _ _).mpr h)

theorem parses_iff {Cursor Stmt : Type} (g : Grammar Cursor Stmt) (fuel : Nat) (start : Cursor)
    (out : Except Diagnostic (List Stmt × Cursor)) :
    Parses g fuel start out ↔ parse g fuel start = out := by
  constructor
  · intro h
    induction h with
    | exhausted => rfl
    | smallError h => simp [parse, h, bind, Except.bind]
    | boundaryError h step | last h step =>
      simp [parse, h, (advances_iff _ _).mp step, bind, Except.bind, pure, Except.pure]
    | cons h step _ ih | nextError h step _ ih =>
      simp [parse, h, (advances_iff _ _).mp step, ih, bind, Except.bind, pure, Except.pure]
  · induction fuel generalizing start out with
    | zero => rintro rfl; exact .exhausted
    | succ fuel ih =>
      rintro rfl
      cases h : g.small start with
      | error error => simpa [parse, h, bind, Except.bind] using
          (Parses.smallError (n := fuel) h)
      | ok value =>
        obtain ⟨stmt, reached⟩ := value
        cases step : boundary (g.tokens reached) with
        | error error => simpa [parse, h, step, bind, Except.bind] using
            (Parses.boundaryError (n := fuel) h ((advances_iff _ _).mpr step))
        | ok boundaryResult =>
          cases boundaryResult with
          | done tail => simpa [parse, h, step, bind, Except.bind, pure, Except.pure] using
              (Parses.last (n := fuel) h ((advances_iff _ _).mpr step))
          | next tail =>
            have trace := ih (g.resume reached tail) _ rfl
            cases suffix : parse g fuel (g.resume reached tail) with
            | error error =>
              rw [suffix] at trace
              simpa [parse, h, step, suffix, bind, Except.bind] using
                (Parses.nextError h ((advances_iff _ _).mpr step) trace)
            | ok value =>
              obtain ⟨body, rest⟩ := value
              rw [suffix] at trace
              simpa [parse, h, step, suffix, bind, Except.bind, pure, Except.pure] using
                (Parses.cons h ((advances_iff _ _).mpr step) trace)

theorem follows_iff (kind : TokenKind) (arm : Arm) : Follows kind arm ↔ armAfter kind = arm := by
  constructor
  · intro attached
    cases attached with
    | elifArm | elseArm => simp [armAfter]
    | none notElif notElse => simp [armAfter, notElif, notElse]
  · rintro rfl
    by_cases isElif : kind = .keyword "elif"
    · subst kind; simpa [armAfter] using Follows.elifArm
    · by_cases isElse : kind = .keyword "else"
      · subst kind; simpa [armAfter] using Follows.elseArm
      · simpa [armAfter, isElif, isElse] using (Follows.none isElif isElse)

end Silmaril.Proofs.Languages.Starlark.Frontend.InlineSuite
