module

public import Silmaril.Machine.SQLite.SelectDigit.Defs
public import Silmaril.Formats.Grammar.Prefix.Contract.Thms
import Silmaril.Proofs.Machine.SQLite.SelectDigit.Basic

/-! # Judgments for the digit provider and its caller

The provider theorem checks Neel Krishnaswami's scalar SSA term semantics
as interpreted by SimpleProfiles. See NOTICES/KrishnaswamiSSA.
-/

public section

namespace Silmaril.Machine.SQLite.SelectDigit

open Formats.Grammar.Prefix Logic.Hoare

/-- The subtraction in the interpreted body cannot wrap under this guard. -/
theorem decode_eq (b : UInt8) (h : 48 ≤ b.toNat) : decode b = b.toNat - 48 :=
  Proofs.Machine.SQLite.SelectDigit.decode_eq b h

theorem digit_models : Models digit digitSpec :=
  Proofs.Machine.SQLite.SelectDigit.digit_models

/-- Replacing the digit implementation needs its semantic contract, including
the remainder. Matching the symbol and type alone does not suffice. -/
theorem statement_models {p : Parser Nat} (hp : Models p digitSpec) :
    Models (statement p) statementSpec :=
  Proofs.Machine.SQLite.SelectDigit.statement_models hp

/-- This comparison of relations mentions no implementation. -/
theorem spec_eq (k : Key) : spec k = Spec.ofPrefix (grammar k) :=
  Proofs.Machine.SQLite.SelectDigit.spec_eq k

theorem verified {p : Parser Nat} (hp : Models p digitSpec) :
    Bundle.Valid (Contract.entries (code p) spec) :=
  Contract.valid_iff_models.mpr fun
    | .digit => hp
    | .statement => statement_models hp

instance : Bundle.Valid (Contract.entries (code digit) spec) := verified digit_models

instance : Bundle.Valid (Contract.specEntries spec grammar) :=
  Contract.valid_specs_iff.mpr spec_eq

theorem grammar_verified (p : Parser Nat) [Bundle.Valid (Contract.entries (code p) spec)] :
    Bundle.Valid (Contract.entries (code p) (fun k => Spec.ofPrefix (grammar k))) :=
  Contract.grammar spec

theorem models (k : Key) : Models (code digit k) (Spec.ofPrefix (grammar k)) :=
  Contract.valid_iff_models.mp (grammar_verified digit) k

/-- The single-statement reader rejects trailing bytes. -/
theorem read_iff (input : List UInt8) (value : Nat) :
    Contract.whole (statement digit) input = some value ↔ statementGrammar value input :=
  Contract.whole_iff (models .statement) input value

end Silmaril.Machine.SQLite.SelectDigit
