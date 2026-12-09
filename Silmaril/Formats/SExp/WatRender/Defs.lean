module

public import Silmaril.Formats.SExp.EncodingWatExec
public import Silmaril.Formats.SExp.Printer

@[expose] public section

/-! # Printed WAT documents: the lexical contract

A WAT document `doc trees` is printed by writing each tree with `printSExp2With f` (lists as
`(x y z)` with single spaces) and joining the trees with newlines. This file states when such a
text is read back by the executable lexer and bracketer `sexpWatExec? .core3`
(`EncodingWatExec.lean`):

* `AtomOK f a`: the atom printer `f` writes `a` as non-empty text that lexes as the single
  token `a` whenever a space, a newline, `)` or the end of input follows (`SafeNext`).
* `Printable f x`: `x` is a proper tree of such atoms, and the first element of every list does
  not print starting with `;` or `@`. Otherwise `(` would open a block comment or an
  annotation.

The read-back theorem is `sexpWatExec?_printDoc` (`WatRender/Thms.lean`).
-/

namespace Silmaril.Formats.SExpEncoding.Wat.Render

open Silmaril Silmaril.Formats.SExpPrinter

variable (f : Atom → String)

/-- The characters of a printed tree. -/
def pr (x : SExp) : Chars := (printSExp2With f x).toList

/-- The characters of the elements of a list after the first, each preceded by a space. -/
def tailChars (xs : List SExp) : Chars := (xs.map fun x => ' ' :: pr f x).flatten

/-- The characters of a printed document: its trees separated by newlines. -/
def docChars : List SExp → Chars
  | [] => []
  | [x] => pr f x
  | x :: y :: r => pr f x ++ '\n' :: docChars (y :: r)

/-- Characters that may follow a printed token: a space, `)`, a newline, or nothing. -/
def SafeNext (rest : Chars) : Prop := ∀ c, rest.head? = some c → c = ' ' ∨ c = ')' ∨ c = '\n'

/-- The atom printer `f` writes `a` as one token. -/
def AtomOK (a : Atom) : Prop :=
  (f a).toList ≠ [] ∧ ∀ n rest, SafeNext rest →
    lexGo .core3 (n + 1) ((f a).toList ++ rest) = (Tok.atom a :: ·) <$> lexGo .core3 n rest

/-- Printable trees: proper lists of printable atoms, where no list's first element prints
starting with `;` or `@`. -/
inductive Printable : SExp → Prop where
  | atom {a : Atom} : AtomOK f a → Printable (.atom a)
  | list {xs : List SExp} : (∀ x ∈ xs, Printable x) →
      (∀ x, xs.head? = some x → (pr f x).head? ≠ some ';' ∧ (pr f x).head? ≠ some '@') →
      Printable (listOf xs)

mutual
/-- The tokens of a tree. -/
def toks : SExp → List Tok
  | .atom a => [.atom a]
  | .nil => [.lp, .rp]
  | .cons x r => .lp :: (toks x ++ tailToks r ++ [.rp])
/-- The tokens of the elements of a list's tail. -/
def tailToks : SExp → List Tok
  | .cons x r => toks x ++ tailToks r
  | _ => []
end

/-- The tokens of a sequence of trees. -/
def elemToks (xs : List SExp) : List Tok := (xs.map toks).flatten

end Silmaril.Formats.SExpEncoding.Wat.Render
