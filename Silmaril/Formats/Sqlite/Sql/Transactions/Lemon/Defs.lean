module
public import Silmaril.Formats.Lemon.Table.Defs

/-! A scoped semantic algebra for unnamed transaction commands. The caller
selects the production by source occurrence and supplies the RHS values top first. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Sql.Transactions.Lemon

open Silmaril.Formats.Lemon.Table (Production)

inductive TransactionMode where
  | deferred
  | immediate
  | exclusive
  deriving DecidableEq, Repr

/-- The syntax projected by the unnamed-transaction reduction algebra. -/
inductive TransactionStatement where
  | begin (mode : TransactionMode)
  | commit
  | rollback
  deriving DecidableEq, Repr

inductive TransactionValue where
  | other
  | mode (value : TransactionMode)
  | unnamedSuffix
  | statement (value : TransactionStatement)

/-- Project begin modes and unnamed BEGIN, COMMIT/END and ROLLBACK commands.
A command reduction can occur before a later syntax error. A caller consuming
this projection as a complete statement must check the whole parser trace. -/
def transactionReduction (production : Production) (rhs : List TransactionValue) : TransactionValue :=
  match production.lhs, production.rhs.toList, rhs with
  | "transtype", [], [] => .mode .deferred
  | "transtype", [.terminal "DEFERRED"], [_] => .mode .deferred
  | "transtype", [.terminal "IMMEDIATE"], [_] => .mode .immediate
  | "transtype", [.terminal "EXCLUSIVE"], [_] => .mode .exclusive
  | "trans_opt", [], [] | "trans_opt", [.terminal "TRANSACTION"], [_] => .unnamedSuffix
  | "cmd", [.terminal "BEGIN", .nonterminal "transtype", .nonterminal "trans_opt"],
      [.unnamedSuffix, .mode mode, _] => .statement (.begin mode)
  | "cmd", [.multiTerminal ["COMMIT", "END"], .nonterminal "trans_opt"],
      [.unnamedSuffix, _] => .statement .commit
  | "cmd", [.terminal "ROLLBACK", .nonterminal "trans_opt"],
      [.unnamedSuffix, _] => .statement .rollback
  | _, _, _ => .other

end Silmaril.Formats.Sqlite.Sql.Transactions.Lemon
