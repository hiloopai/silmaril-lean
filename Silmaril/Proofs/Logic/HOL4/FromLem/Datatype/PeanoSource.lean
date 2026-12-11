module

import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Defs
import all Silmaril.Logic.Lem.Datatype.Source.Check
import all Silmaril.Logic.Lem.Datatype.Source.Types.Check
import all Silmaril.Logic.Lem.Datatype.Thms
import Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Shape
public import Silmaril.Logic.HOL4.FromLem.Datatype.Peano.Source

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Peano

open Silmaril.Logic Silmaril.Logic.Lem
open Silmaril.Logic.HOL4.FromLem Silmaril.Logic.HOL4.FromLem.Datatype.Peano

private theorem verify {f} (p : Surface.parseFile source = .ok f) (ok : (elaborate f).isSome)
    (same : (elaborate f).get ok = ⟨_, group⟩) : parseGroup = some ⟨_, group⟩ := by
  unfold parseGroup
  rw [p]
  exact (Option.some_get ok).symm.trans (congrArg some same)

set_option maxRecDepth 4000 in
public theorem parsed : parseGroup = some ⟨_, group⟩ := by
  have p : Surface.parseFile source = Surface.parseFile source := rfl
  conv at p => rhs; cbv
  refine verify p (by decide +kernel) ?_
  apply congrArg (Lem.Datatype.Adapter.Schema.mk _)
  exact same_group decl _ rfl

variable {O : HOL4.TypeOps} (B : Library O) (fresh : O head = none)

public theorem generated : GeneratedHere B fresh := by
  have ok : (generate B fresh).isSome := rfl
  exact ⟨_, (Option.some_get ok).symm, rfl, rfl, rfl⟩

end Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Peano
