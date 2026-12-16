module

public import Silmaril.Formats.Grammar.Prefix.Defs
public import Silmaril.SSA.SimpleProfiles.Syntax

/-! # A SQLite-style constant SELECT

One ASCII digit, one space and a mandatory semicolon. The semantic
action uses Neel Krishnaswami's typed λ_iter via SimpleProfiles.
See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.SelectDigit

open Formats.Grammar.Prefix
open Formats.Tokenization (Bytes Family)
open Silmaril.SSA.SimpleProfiles (Body scalar acyclic binary)
open Silmaril.SSA.SimpleProfiles renaming literal → constant

def lead : Bytes := [83, 69, 76, 69, 67, 84, 32]

/-- The standalone grammar describes the consumed word and its numeric meaning. -/
def digitGrammar : Family Nat := fun n bs =>
  ∃ b : UInt8, 48 ≤ b.toNat ∧ b.toNat ≤ 57 ∧ n = b.toNat - 48 ∧ bs = [b]

def statementGrammar : Family Nat := fun n bs =>
  ∃ word, digitGrammar n word ∧ bs = lead ++ word ++ [59]

/-- Modular subtraction. The caller checks the range before invoking this body. -/
def decimal : Body scalar .pure ⟨[.i8], some .i8⟩ where
  term := binary (t := .i8) (by decide) .subi (.var .z) (constant .i8 48#8)
  finite := by simp [acyclic, binary, constant]

def decode (b : UInt8) : Nat :=
  (show BitVec 8 from (decimal.tree (b.toBitVec, ())).value).toNat

def digit : Parser Nat
  | [] => none
  | b :: rest =>
    if 48 ≤ b.toNat ∧ b.toNat ≤ 57 then some (decode b, rest) else none

def digitSpec : Spec Nat := fun input n rest =>
  ∃ b : UInt8, input = b :: rest ∧ 48 ≤ b.toNat ∧ b.toNat ≤ 57 ∧ n = b.toNat - 48

/-- The digit provider is an explicit import. The caller resumes on its remainder. -/
def statement (provider : Parser Nat) : Parser Nat :=
  bind (literal lead) fun _ =>
    bind provider fun n =>
      bind (literal [59]) fun _ rest => some (n, rest)

def statementSpec : Spec Nat :=
  Spec.bind (Spec.literal lead) fun _ =>
    Spec.bind digitSpec fun n =>
      Spec.bind (Spec.literal [59]) fun _ input value rest => value = n ∧ input = rest

inductive Key where
  | digit
  | statement
  deriving DecidableEq, Repr

def code (provider : Parser Nat) : Key → Parser Nat
  | .digit => provider
  | .statement => statement provider

def spec : Key → Spec Nat
  | .digit => digitSpec
  | .statement => statementSpec

def grammar : Key → Family Nat
  | .digit => digitGrammar
  | .statement => statementGrammar

end Silmaril.Machine.SQLite.SelectDigit
