module

public import NinjaDecode
public import Silmaril.Machine.BNIL.Ninja.Check

open Silmaril.Machine.BNIL

-- Structural equality is used only at the checked frontend boundary.
deriving instance DecidableEq for Endian, Unary, Binary, Cast, Expr, Stmt, Phi, Term, Block,
  Function, Program

@[expose] public section

namespace BnilVarint

/-- Compare the entire AST produced by the ordinary importer against the
    syntax-directed translation of the separately decoded export. -/
def certify (src : Ninja.Lift) (p : Program) : Except String Unit := do
  unless src.safe do throw "unsafe scratch allocation or unsupported embedded load"
  unless src.emit = p do throw "import does not match the source lift"

/-- Checked entry point. The result retains the pre-import syntax as well as
    the actual imported program, with no dependence on concrete test inputs. -/
def checkedImport (tier : Tier) (root : Lean.Json) : Except String (Ninja.Lift × Program) := do
  let src ← decodeLift tier root
  let p ← importTier tier root
  certify src p
  return (src, p)

end BnilVarint
