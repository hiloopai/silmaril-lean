module

public import Silmaril.Languages.Starlark.Frontend.Lexer.Quoted.Operational.Defs
import Silmaril.Languages.Starlark.Frontend.Lexer.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend.Quoted

open Silmaril.Languages.Starlark.Frontend
open Silmaril.Languages.Starlark.Frontend.Quoted

theorem octal_iff (cap : Nat) (input digits : List Char) : OctalRuns cap input digits ↔ takeOctal cap input = digits := by
  constructor
  · intro read
    induction read with
    | cap | empty => rfl
    | stop h => simp [takeOctal, h]
    | digit h _ ih => simp [takeOctal, h, ih]
  · rintro rfl
    induction cap generalizing input with
    | zero => exact .cap
    | succ cap ih =>
      cases input with
      | nil => exact .empty
      | cons c rest =>
        cases h : isOctal c with
        | false => simpa [takeOctal, h] using OctalRuns.stop (cap := cap) (rest := rest) h
        | true => simpa [takeOctal, h] using OctalRuns.digit h (ih rest)

private theorem length_le_width (input : List Char) : input.length ≤ (input.map Char.utf8Size).sum := by
  induction input with
  | nil => simp
  | cons c _ ih =>
    have := c.utf8Size_pos
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem short_iff (width : Nat) (input : List Char) :
    short width input = true ↔ (input.map Char.utf8Size).sum < width := by
  by_cases fits : input.length ≤ width
  · simp [short, List.take_of_length_le fits]
  · have whole := length_le_width input
    have prefixWidth := length_le_width (input.take width)
    simp only [List.length_take, Nat.min_eq_left (by omega : width ≤ input.length)] at prefixWidth
    change decide (((input.take width).map Char.utf8Size).sum < width) = true ↔ _
    rw [decide_eq_true_eq]
    omega

private theorem mapped_cons {α β : Type} (r : Except EscapeError α) (f : α → β) :
    (do let v ← r; pure (f v)) = r.map f := by cases r <;> rfl

theorem escape_iff (input : List Char) (out : Except EscapeError (Option Char × List Char)) :
    Escapes input out ↔ escape input = out := by
  constructor
  · intro read
    cases read with
    | truncated => rfl
    | continuation h | simple h | unknown h => simp only [escape, h]
    | octal h digits => simp only [escape, h, (octal_iff ..).mp digits, mapped_cons]
    | short h small => simp only [escape, h, small, ite_true]; rfl
    | invalid h small value => simp only [escape, h, small, Bool.false_eq_true, ite_false, value]; rfl
    | fixed h small value => simp only [escape, h, small, Bool.false_eq_true, ite_false, value, mapped_cons]
  · rintro rfl
    cases input with
    | nil => exact .truncated
    | cons c rest =>
      cases h : tag c with
      | continuation => simpa only [escape, h] using Escapes.continuation (rest := rest) h
      | simple decoded => simpa only [escape, h] using Escapes.simple (rest := rest) h
      | unknown => simpa only [escape, h] using Escapes.unknown (rest := rest) h
      | octal seed =>
        simpa only [escape, h, mapped_cons] using Escapes.octal h ((octal_iff 2 rest _).mpr rfl)
      | fixed form =>
        cases small : short form.width rest with
        | true =>
          simp only [escape, h, small, ite_true]
          exact .short h small
        | false =>
          cases value : hexValue (rest.take form.width) with
          | none =>
            simp only [escape, h, small, Bool.false_eq_true, ite_false, value]
            exact .invalid h small value
          | some n =>
            simpa only [escape, h, small, Bool.false_eq_true, ite_false, value, mapped_cons] using Escapes.fixed h small value

theorem rest_le {input rest : List Char} {emitted : Option Char} (ran : Escapes input (.ok (emitted, rest))) :
    rest.length ≤ input.length := by
  have shape : ∀ out, Escapes input out →
      match out with | .ok (_, tail) => tail.length ≤ input.length | .error _ => True := by
    intro out read
    cases read with
    | continuation | simple => simp
    | truncated | unknown | short | invalid => trivial
    | @octal c rest seed digits _ _ =>
      cases octalScalar (octalValue seed digits) <;> simp [Except.map, List.length_drop] <;> omega
    | @fixed c form rest value _ _ _ =>
      cases fixedScalar form value <;> simp [Except.map, List.length_drop] <;> omega
  exact shape _ ran

private theorem cooked_total (input : List Char) : ∃ out, Cooked input out := by
  cases input with
  | nil => exact ⟨_, .done⟩
  | cons c rest =>
    by_cases slash : c = '\\'
    · subst c
      cases step : escape rest with
      | error e => exact ⟨_, .failed ((escape_iff ..).mpr step)⟩
      | ok result =>
        obtain ⟨emitted, tail⟩ := result
        have read := (escape_iff ..).mpr step
        have smaller := rest_le read
        obtain ⟨out, readTail⟩ := cooked_total tail
        cases emitted with
        | none => exact ⟨_, .continued read readTail⟩
        | some ch => exact ⟨_, .emitted read readTail⟩
    · obtain ⟨out, readTail⟩ := cooked_total rest
      exact ⟨_, .plain slash readTail⟩
termination_by input.length
decreasing_by all_goals simp_wf <;> omega

private theorem cooked_go {body : List Char} {out : Except EscapeError (List Char)} (read : Cooked body out)
    (fuel : Nat) (large : body.length < fuel) (acc : List Char) :
    decode.go fuel body acc = out.map (acc.reverse ++ ·) := by
  induction read generalizing fuel acc with
  | done => cases fuel <;> simp [decode.go, Except.map]
  | @plain c rest out nonSlash _ ih =>
    cases fuel with
    | zero => simp at large
    | succ fuel =>
      have fits : rest.length < fuel := by simpa using large
      simp only [decode.go, ite_eq_right nonSlash]
      rw [ih fuel fits]
      cases out <;> simp [Except.map, List.reverse_cons, List.append_assoc]
  | failed step =>
    cases fuel with
    | zero => simp at large
    | succ fuel => simp only [decode.go, (escape_iff ..).mp step]; rfl
  | @continued input rest out step _ ih =>
    cases fuel with
    | zero => simp at large
    | succ fuel =>
      have fits : rest.length < fuel := by have := rest_le step; simp at large; omega
      simp only [decode.go, (escape_iff ..).mp step, bind, Except.bind, Option.elim]
      exact ih fuel fits acc
  | @emitted input rest out c step _ ih =>
    cases fuel with
    | zero => simp at large
    | succ fuel =>
      have fits : rest.length < fuel := by have := rest_le step; simp at large; omega
      simp only [decode.go, (escape_iff ..).mp step, bind, Except.bind, Option.elim]
      rw [ih fuel fits]
      cases out <;> simp [Except.map, List.reverse_cons, List.append_assoc]

theorem decode_iff (raw : Bool) (body : List Char) (out : Except EscapeError String) :
    Decodes raw body out ↔ decode raw body = out := by
  have sound : ∀ r b o, Decodes r b o → decode r b = o := by
    intro r b o read
    cases read with
    | raw => rfl
    | cooked read =>
      simp only [decode, Bool.false_eq_true, ite_false, cooked_go read _ (Nat.lt_succ_self _) [],
        List.reverse_nil, List.nil_append]
      cases ‹Except EscapeError (List Char)› <;> rfl
  refine ⟨sound raw body out, ?_⟩
  rintro rfl
  cases raw with
  | true => exact .raw
  | false =>
    obtain ⟨_, read⟩ := cooked_total body
    have derivation := Decodes.cooked read
    rw [sound _ _ _ derivation]
    exact derivation

end Silmaril.Proofs.Languages.Starlark.Frontend.Quoted
