module

public import Silmaril.Logic.Lem.Pattern.Linker.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Linker.Origin

/-! # Recover pattern semantics from the common linker's judgments -/

public section
namespace Silmaril.Logic.Lem.Pattern.Linker

open Core Elaboration

variable {P : Profile} {target : Surface.Target} {D : TypeModel} {v : World}
  {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {e : Surface.ExprNode} {a : Ty ps.length} {code : Linked v.frag ps.length ls.length}

theorem origin (h : Lowers v ns ps ls Γ e a code) (hr : v.rules = some (rulesWith P target D))
    (he : needsStep e) : Origin P v ns ps ls Γ e a code :=
  Proofs.origin h hr he

end Silmaril.Logic.Lem.Pattern.Linker
