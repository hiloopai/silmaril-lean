module

public import Silmaril.Logic.Lem.Surface.Parser.Schemes.Defs
public import Silmaril.Logic.Lem.Surface.Parser.TypeGroups.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Schemes
import Silmaril.Proofs.Logic.Lem.Surface.Parser.SchemesComplete

/-! # Equivalence for quantified schemes and instance arguments -/

public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

theorem quantification_sound {inst q} (h : (quantification inst).run ⟨ts,i⟩ = .ok (q,u)) :
    u.tokens = ts ∧ QuantSyntax ts inst i q u.index :=
  Proofs.Logic.Lem.Surface.Parser.quant_sound h

theorem SchemeSyntax.covers {x} (h : SchemeSyntax ts i x j) : ∃ s, Covers ts i j s :=
  Proofs.Logic.Lem.Surface.Parser.scheme_cover h

theorem scheme_sound {x} (h : scheme.run ⟨ts,i⟩ = .ok (x,u)) : u.tokens = ts ∧ SchemeSyntax ts i x u.index :=
  Proofs.Logic.Lem.Surface.Parser.scheme_sound h

theorem scheme_complete {x} (h : SchemeSyntax ts i x j) (hf : TypeEnd ts j) : Reads scheme ts i x j :=
  Proofs.Logic.Lem.Surface.Parser.scheme_complete h hf

theorem scheme_iff {x} (hf : TypeEnd ts j) : Reads scheme ts i x j ↔ SchemeSyntax ts i x j :=
  ⟨fun h => (scheme_sound h).2,fun h => scheme_complete h hf⟩

theorem instanceArg_sound {x} (h : instanceArg.run ⟨ts,i⟩ = .ok (x,u)) :
    u.tokens = ts ∧ InstanceArgSyntax ts i x u.index :=
  Proofs.Logic.Lem.Surface.Parser.instanceArg_sound h

theorem instanceArg_iff {x} (hf : SymbolAt ts j ")") : Reads instanceArg ts i x j ↔ InstanceArgSyntax ts i x j :=
  ⟨fun h => (instanceArg_sound h).2,fun h => Proofs.Logic.Lem.Surface.Parser.instanceArg_complete h hf⟩

end Silmaril.Logic.Lem.Surface.Parser
