module

public import Silmaril.Formats.Tokenization.Literal.Scanner.Thms

/-! Reduction rules for checking concrete demo scans through the public scanner laws. -/

public section

namespace Silmaril.Proofs.Formats.Tokenization.Literal.Demo

open Silmaril.Formats.Tokenization.Literal
open Silmaril.Formats.Tokenization.Literal.Scanner

theorem scanBy_nil {α τ : Type} (classifier : α → Class) (lookup : Lookup (List α) τ) :
    scanBy classifier lookup [] = [] := by
  cases h : scanBy classifier lookup [] with
  | nil => rfl
  | cons t ts =>
    have hm : t ∈ scanBy classifier lookup [] := by rw [h]; simp
    exact False.elim (scanBy_nonempty classifier lookup [] t hm
      (List.flatMap_eq_nil_iff.mp (scanBy_lossless classifier lookup []) t hm))

theorem scanBy_cons {α τ : Type} (classifier : α → Class) (lookup : Lookup (List α) τ)
    (head : α) (tail : List α) :
    scanBy classifier lookup (head :: tail) =
      match classifier head with
      | .word =>
        let isWord := fun a => classifier a == .word
        let lexeme := head :: tail.takeWhile isWord
        ⟨lexeme, (lookup lexeme).elim .unknown .matched⟩ ::
          scanBy classifier lookup (tail.dropWhile isWord)
      | .whitespace =>
        let isSpace := fun a => classifier a == .whitespace
        ⟨head :: tail.takeWhile isSpace, .whitespace⟩ ::
          scanBy classifier lookup (tail.dropWhile isSpace)
      | .punctuation =>
        let extra := (tail.takeWhile fun a => classifier a == .punctuation).length
        let d := choose (fun n => lookup (head :: tail.take n)) 0 extra
        ⟨head :: tail.take d.extra, d.kind⟩ :: scanBy classifier lookup (tail.drop d.extra) := by
  cases h : classifier head with
  | word => simpa only [h] using scanBy_word classifier lookup head tail h
  | whitespace => simpa only [h] using scanBy_whitespace classifier lookup head tail h
  | punctuation => simpa only [h] using scanBy_punctuation classifier lookup head tail h

end Silmaril.Proofs.Formats.Tokenization.Literal.Demo
