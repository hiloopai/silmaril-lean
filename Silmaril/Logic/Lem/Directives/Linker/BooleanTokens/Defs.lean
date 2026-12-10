module

public import Silmaril.Logic.Lem.Directives.Linker.BooleanTokens
public import Silmaril.Logic.Lem.Pattern.Linker.Defs

/-! # Policy for reasoning about Bool.lem's patterns and representations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.BooleanTokens
open Core Elaboration

/-- Pattern rules check the original function definitions. Only the
Boolean token policy assigns meanings to quoted terms. -/
def withPatterns (t : Surface.Target) (D : TypeModel) : Rules :=
  ((Linker.rules t).union (rules t) rfl).union (Pattern.Linker.rules t D) rfl

/-- The canonical source symbol agrees with an interpretation satisfying
the token's logical law, in the final development. -/
def Implements (t : Surface.Target) (v : World) (owner : Key) (p : Surface.Path) (text : String) : Prop :=
  ∃ (s : Scope) (k : Key), s.path = owner ∧ Address s.visible .function p k ∧
    ∃ (sig : Signature) (b : Body v.frag sig.scheme),
      Meaning t v.frame Fin.elim0 (.backend text) sig.result b ∧ Denotes v.frame v.frame k sig b

end Silmaril.Logic.Lem.Directives.Linker.BooleanTokens
