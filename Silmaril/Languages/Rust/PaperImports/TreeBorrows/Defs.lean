module

public import Silmaril.SSA.RVSDG.ActionScript.Imports.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.Defs

/-! # Imports for Tree Borrows reads, writes and retags -/

@[expose] public section

namespace Silmaril.Languages.Rust.PaperImports.TreeBorrows

open Silmaril.Semantics.Rust.TreeBorrows
open Silmaril.SSA.RVSDG.ActionScript.Imports (Adapter)

inductive Name where
  | read
  | write
  | retag
  deriving DecidableEq, Repr

def Operand : Name → Type
  | .read => Tag
  | .write => Tag × UInt8
  | .retag => Tag × BorrowKind

/-- Retags pass their borrow kind to the model's implicit-read step. The import
leaves path tags, byte observations and permission diagnostics intact. -/
def adapter : Adapter Action State Observation Fault where
  Name := Name
  Operand := Operand
  encode
    | .read via => ⟨.read, via⟩
    | .write via value => ⟨.write, (via, value)⟩
    | .retag parent kind => ⟨.retag, (parent, kind)⟩
  decode
    | .read, via => .read via
    | .write, (via, value) => .write via value
    | .retag, (parent, kind) => .retag parent kind
  decode_encode action := by cases action <;> rfl
  step := State.step

end Silmaril.Languages.Rust.PaperImports.TreeBorrows
