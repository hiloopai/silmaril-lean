module

public import Silmaril.Logic.Lem.Numeric.Adapter.Defs
public import Silmaril.Logic.Lem.Elaboration.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Defs

/-! # A named claim computed from Lem source by the kernel -/

namespace Silmaril.Logic.Lem.Numeric.Adapter.Examples
open Elaboration

@[expose] public def source : Sources :=
  [("test.lem", "assert p : ([|false;true|].[1 .. 2]).[0]")]

@[expose] public def observations (ss : Sources) : Option (List (Key × Bool)) :=
  (linkSourcesWith (rules .hol .unit) (Vector.types .unit) (adapter .hol .unit).hooks ss).toOption.map
    fun d => d.development.claims.map fun c => (c.key, c.run)

private def checkFiles (fs : List Surface.File) : Option (List (Key × Bool)) :=
  (linkFilesWith (rules .hol .unit) (Vector.types .unit) (adapter .hol .unit).hooks fs).toOption.map
    fun b => b.claims.map fun c => (c.key, c.run)

private theorem stages (ss : Sources) : observations ss = (parseSources ss).toOption.bind checkFiles := by
  unfold observations linkSourcesWith
  split <;> rename_i v h <;> simp only [h, Except.toOption, Option.bind]
  · rfl
  · unfold checkFiles; cases linkFilesWith (rules .hol .unit) (Vector.types .unit) (adapter .hol .unit).hooks v <;> rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
public theorem slice_index : observations source = some [(["Test", "p"], true)] := by
  rw [stages]
  conv => lhs; arg 1; cbv
  decide +kernel

end Silmaril.Logic.Lem.Numeric.Adapter.Examples
