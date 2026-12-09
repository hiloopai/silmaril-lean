module

public import Silmaril.Languages.Starlark.Frontend.Lexer.Quoted.Bytes.Operational.Defs
import Silmaril.Languages.Starlark.Frontend.Lexer.Quoted.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend.QuotedBytes
open Silmaril.Languages.Starlark.Frontend.Quoted

private theorem textStep {c : Char} {rest : List Char} (noOctal : ∀ d, tag c ≠ .octal d)
    (noHex : tag c ≠ .fixed .hex) :
    byteEscape (c :: rest) = (escape (c :: rest)).map (fun (decoded, suffix) => (utf8Piece decoded, suffix)) := by
  cases kind : tag c with
  | octal d => exact (noOctal d kind).elim
  | fixed form => cases form <;> simp_all [byteEscape]
  | _ => simp only [byteEscape, kind]

private theorem step_sound {input out} (ran : ByteEscapes input out) : byteEscape input = out := by
  cases ran with
  | truncated => rfl
  | octal kind digits fits => simp [byteEscape, kind, (octal_iff ..).mp digits, Nat.not_lt.mpr fits]
  | largeOctal kind digits above => simp [byteEscape, kind, (octal_iff ..).mp digits, above]
  | shortHex kind small => simp [byteEscape, kind, small]
  | invalidHex kind small v => simp [byteEscape, kind, small, v]
  | hex kind small v => simp [byteEscape, kind, small, v]
  | text noOctal noHex read | textFault noOctal noHex read =>
    rw [textStep noOctal noHex, (escape_iff ..).mp read]; rfl

private theorem step_runs (input : List Char) : ByteEscapes input (byteEscape input) := by
  cases input with
  | nil => exact .truncated
  | cons c rest =>
    by_cases octal : ∃ d, tag c = .octal d
    · obtain ⟨d, kind⟩ := octal
      have digits := (octal_iff 2 rest _).mpr rfl
      by_cases fits : octalValue d (takeOctal 2 rest) ≤ 255
      · simpa [byteEscape, kind, Nat.not_lt.mpr fits] using ByteEscapes.octal kind digits fits
      · have above := Nat.lt_of_not_ge fits
        simpa [byteEscape, kind, above] using ByteEscapes.largeOctal kind digits above
    · by_cases hex : tag c = .fixed .hex
      · cases small : short 2 rest with
        | true => simpa [byteEscape, hex, small] using ByteEscapes.shortHex (rest := rest) hex small
        | false =>
          cases v : hexValue (rest.take 2) with
          | none => simpa [byteEscape, hex, small, v] using ByteEscapes.invalidHex hex small v
          | some n => simpa [byteEscape, hex, small, v] using ByteEscapes.hex hex small v
      · have noOctal d : tag c ≠ .octal d := fun h => octal ⟨d, h⟩
        rw [textStep (rest := rest) noOctal hex]
        cases out : escape (c :: rest) with
        | error => exact .textFault noOctal hex ((escape_iff ..).mpr out)
        | ok pair => obtain ⟨_, _⟩ := pair; exact .text noOctal hex ((escape_iff ..).mpr out)

theorem byteEscapes_iff (input : List Char) (out : Except EscapeError (List UInt8 × List Char)) :
    ByteEscapes input out ↔ byteEscape input = out :=
  ⟨step_sound, fun eq => eq ▸ step_runs input⟩

private theorem rest_le {input bytes rest} (ran : ByteEscapes input (.ok (bytes, rest))) :
    rest.length ≤ input.length := by
  cases ran with
  | octal _ _ _ => simp [List.length_drop]; omega
  | hex _ _ _ => simp [List.length_drop]; omega
  | text _ _ read => exact escape_rest_le read

private theorem body_runs (fuel : Nat) (input : List Char) (fits : input.length < fuel) :
    ∃ out, ByteBodies input out := by
  induction fuel generalizing input with
  | zero => omega
  | succ fuel ih =>
    cases input with
    | nil => exact ⟨_, .done⟩
    | cons c tail =>
      by_cases slash : c = '\\'
      · subst c
        cases step : byteEscape tail with
        | error error => exact ⟨_, .fault ((byteEscapes_iff ..).mpr step)⟩
        | ok result =>
          obtain ⟨piece, rest⟩ := result
          have ran := (byteEscapes_iff ..).mpr step
          have shorter := rest_le ran
          obtain ⟨_, next⟩ := ih rest (by simp at fits; omega)
          exact ⟨_, .escaped ran next⟩
      · obtain ⟨_, next⟩ := ih tail (by simpa using fits)
        exact ⟨_, .scalar slash next⟩

private theorem body_sound {input out} (ran : ByteBodies input out) :
    ∀ fuel, input.length < fuel → ∀ acc,
      decodeBytes.go fuel input acc = out.map (acc.reverse ++ ·) := by
  induction ran with
  | done => intro fuel _ acc; cases fuel <;> simp [decodeBytes.go, Except.map]
  | scalar nonSlash _ ih =>
    intro fuel fits acc
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [decodeBytes.go, ite_eq_right nonSlash]
      rw [ih fuel (by simpa using fits)]
      cases ‹Except EscapeError (List UInt8)› <;> simp [Except.map, List.append_assoc]
  | fault step =>
    intro fuel fits acc
    cases fuel with
    | zero => omega
    | succ fuel => simp [decodeBytes.go, step_sound step, Except.map, bind, Except.bind]
  | escaped step _ ih =>
    intro fuel fits acc
    cases fuel with
    | zero => omega
    | succ fuel =>
      have short := rest_le step
      simp only [decodeBytes.go, step_sound step, bind, Except.bind]
      rw [ih fuel (by simp at fits; omega)]
      cases ‹Except EscapeError (List UInt8)› <;> simp [Except.map, List.append_assoc]

theorem decodesBytes_iff (raw : Bool) (input : List Char) (out : Except EscapeError (Array UInt8)) :
    DecodesBytes raw input out ↔ decodeBytes raw input = out := by
  have sound : ∀ result, DecodesBytes raw input result → decodeBytes raw input = result := by
    intro result read
    cases read with
    | raw => rfl
    | cooked ran =>
      simp only [decodeBytes, Bool.false_eq_true, ite_false, body_sound ran _ (Nat.lt_succ_self _) [],
        List.reverse_nil, List.nil_append]
      cases ‹Except EscapeError (List UInt8)› <;> rfl
  refine ⟨sound out, fun eq => ?_⟩
  cases raw with
  | true => rw [← eq]; exact .raw
  | false =>
    obtain ⟨_, ran⟩ := body_runs (input.length + 1) input (Nat.lt_succ_self _)
    have read := DecodesBytes.cooked ran
    rw [← eq, sound _ read]
    exact read

end Silmaril.Proofs.Languages.Starlark.Frontend.QuotedBytes
