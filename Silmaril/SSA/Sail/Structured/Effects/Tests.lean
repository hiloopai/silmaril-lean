module

import Silmaril.SSA.Sail.Structured.Effects.Thms

/-! # Exact declaration and purity regressions -/

namespace Silmaril.Sail.Structured.Effects2017

-- Supply effects for a register read and a memory write separately.
private def possible : Closed := .union (.set [.rreg]) (.set [.wmem])

example : DeclarationOK (.set [.wmem, .rreg, .wmem]) possible :=
  (checkDeclaration_iff _ _).mp (by decide)

-- A missing register read and a surplus barrier both fail.
example : checkDeclaration (.set [.wmem]) possible = false := by decide
example : checkDeclaration (.set [.rreg, .wmem, .barr]) possible = false := by decide
example : checkDeclaration (.set [.wreg, .wmem]) possible = false := by decide

example : (Closed.union .pure (.set [])).Pure := (Closed.isPure_iff _).mp (by decide)
example : checkDeclaration .pure possible = false := by decide
example : checkDeclaration (.set [.rmem]) .pure = false := by decide
example : checkDeclaration .pure (.union .pure (.set [])) := by decide

-- An effective address announcement and a value-only write are separate.
example : checkDeclaration (.set [.wmea, .wmv]) (.set [.wmem]) = false := by decide
example : checkDeclaration (.set [.undef]) (.set [.escape]) = false := by decide
example : checkDeclaration (.set [.undef]) (.set [.nondet]) = false := by decide

-- Set equality alone does not certify a supported user declaration.
example : checkCompatible (.set [.lset]) (.set [.lset]) := by decide
example : checkDeclaration (.set [.lset]) (.set [.lset]) = false := by decide
example : checkDeclaration (.set [.lret]) (.set [.lret]) = false := by decide
example : checkDeclaration (.set [.unspec]) (.set [.unspec]) = false := by decide

end Silmaril.Sail.Structured.Effects2017
