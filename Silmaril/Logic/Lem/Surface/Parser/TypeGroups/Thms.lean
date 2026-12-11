module

public import Silmaril.Logic.Lem.Surface.Parser.TypeGroups.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Boundary.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.TypeGroups
import Silmaril.Proofs.Logic.Lem.Surface.Parser.GroupsComplete

/-! # Lem type declaration soundness and completeness -/

public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

variable {ts : Array Token} {i j : Nat}

theorem TypeDefSyntax.covers {d} (h : TypeDefSyntax ts i d j) : ∃ s, Covers ts i j s :=
  Proofs.Logic.Lem.Surface.Parser.typeDef_covers h

theorem typeDef_sound {d u} (h : typeDef.run ⟨ts,i⟩ = .ok (d,u)) :
    u.tokens = ts ∧ TypeDefSyntax ts i d u.index :=
  Proofs.Logic.Lem.Surface.Parser.typeDef_sound h

theorem typeDef_complete {d} (h : TypeDefSyntax ts i d j) (hf : TypeDefEnd ts j) :
    Reads typeDef ts i d j :=
  Proofs.Logic.Lem.Surface.Parser.typeDef_complete h hf

/-- The interval starts at the type's name, after the leading `type` or `and`. -/
theorem typeDef_iff {d} (hf : TypeDefEnd ts j) :
    Reads typeDef ts i d j ↔ TypeDefSyntax ts i d j :=
  ⟨fun h => (typeDef_sound h).2,fun h => typeDef_complete h hf⟩

end Silmaril.Logic.Lem.Surface.Parser
