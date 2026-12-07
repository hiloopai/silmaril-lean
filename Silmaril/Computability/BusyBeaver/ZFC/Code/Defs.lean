module

public import Silmaril.Computability.BusyBeaver.ZFC.Defs
public import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Defs
public import Silmaril.Computability.BusyBeaver.Partrec.Defs

/-! # An explicit search code from an explicit test code

`RefutationTestCode` is data: a concrete numerical code and a proof that it returns zero
exactly on the codes accepted by the exact refutation check. No such value is constructed
here. Given one, `searchCode` and `searchTable` are concrete, with no choice involved.
-/

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.ZFC

open Nat.Partrec (Code)
open Silmaril.Logic.Halting.ZFC

/-- A concrete total code for the exact refutation test, returning zero on acceptance. -/
structure RefutationTestCode where
  code : Code
  eval_eq : ∀ n, code.eval n = Part.some (if Certificates.Godel.coding.check n then 0 else 1)

/-- Minimize the supplied test code on argument zero. -/
def RefutationTestCode.searchCode (test : RefutationTestCode) : Code :=
  PartrecCode.searchZero test.code

/-- The blank-start table produced by the #6146 compiler for the search code. -/
def RefutationTestCode.searchTable (test : RefutationTestCode) : TableCode :=
  PartrecCompiler.compile (test.searchCode, 0)

end Silmaril.Computability.BusyBeaver.ZFC
