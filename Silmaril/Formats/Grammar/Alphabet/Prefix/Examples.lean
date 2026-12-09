module

import Silmaril.Formats.Grammar.Alphabet.Prefix.Thms
import Silmaril.Semantics.Accept.Regex.Thms

/-! Kernel-checked examples of portable ASCII letters, alphanumerics and decimal digits. -/

namespace Silmaril.Formats.Grammar.Alphabet.PrefixExamples

open Silmaril.Accept.Regex (Expr)

example : (latin none).byteParser [0x41, 0x80] = some (0x41, [0x80]) ∧
    (latin none).byteParser [0x7A] = some (0x7A, []) ∧
    (latin none).byteParser [0x40, 0x41] = none ∧
    (latin none).byteParser [0x7B] = none := by decide +kernel

example : Prefix.observe (alnum none).manyBytes [0x5A, 0x30, 0x61, 0x5F, 0x39] =
    some ⟨[0x5A, 0x30, 0x61], 3, [0x5F, 0x39]⟩ := by decide +kernel

example : digit.oneOrMoreBytes [0x30, 0x39, 0x3A, 0x31] =
    some ([0x30, 0x39], [0x3A, 0x31]) ∧
    digit.oneOrMoreBytes [0x2F, 0x39] = none ∧
    digit.oneOrMoreBytes [] = none ∧ digit.manyBytes [] = some ([], []) := by decide +kernel

example : (latin none).manyBytes [0x41, 0xC3, 0xA9, 0x5A] =
    some ([0x41], [0xC3, 0xA9, 0x5A]) ∧
    (latin none).manyBytes [0xFF, 0x41] = some ([], [0xFF, 0x41]) := by decide +kernel

private def allAscii : AsciiClass := fun _ => true

example : allAscii.byteParser [0x7F, 0x80] = some (0x7F, [0x80]) ∧
    allAscii.byteParser [0x80, 0x7F] = none ∧
    Expr.matchB Empty.elim allAscii.scalarRegex [Char.ofNat 0x7F] = true ∧
    Expr.matchB Empty.elim allAscii.scalarRegex [Char.ofNat 0x80] = false ∧
    Expr.matchB Empty.elim allAscii.scalarRegex ['Ā'] = false := by decide +kernel

example : Expr.matchB Empty.elim digit.scalarRegex ['9'] = true ∧
    Expr.matchB Empty.elim digit.scalarRegex ['９'] = false ∧
    Expr.matchB Empty.elim (latin none).scalarRegex ['Ł'] = false := by decide +kernel

private def hexDigit : AsciiClass := fun c => c.toChar.isHexDigit

example : hexDigit.oneOrMoreBytes [0x39, 0x41, 0x66, 0x67] =
    some ([0x39, 0x41, 0x66], [0x67]) := by decide +kernel

-- The full-word matcher accepts the consumed run. A shorter matching word
-- followed by another digit does not satisfy the greedy stopping condition.
example : [0x30] ∈ digit.byteRegex.oneOrMore.eval Empty.elim ∧
    ¬ digit.Stops [0x39, 0x80] ∧
    digit.oneOrMoreBytes [0x30, 0x39, 0x80] = some ([0x30, 0x39], [0x80]) := by
  have runMatcher := Expr.decides_matchB (ρ := Empty.elim) (check := Empty.elim)
    (fun i => i.elim) digit.byteRegex.oneOrMore
  have single := Expr.decides_matchB (ρ := Empty.elim) (check := Empty.elim)
    (fun i => i.elim) digit.byteRegex
  exact ⟨(runMatcher [0x30]).mp (by decide +kernel),
    fun h => h ((single [0x39]).mp (by decide +kernel)), by decide +kernel⟩

end Silmaril.Formats.Grammar.Alphabet.PrefixExamples
