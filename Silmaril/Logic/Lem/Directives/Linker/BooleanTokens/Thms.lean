module

public import Silmaril.Logic.Lem.Directives.Linker.BooleanTokens.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Thms
import Silmaril.Proofs.Logic.Lem.Directives.Linker.BooleanTokens

/-! # Boolean interpretations in composed source developments -/

public section
namespace Silmaril.Logic.Lem.Directives.Linker
open Core Elaboration
variable {t : Surface.Target} {D : TypeModel} {w v : World}

/-- Pattern declarations cannot authorize inline or representation sites. -/
theorem Accounts.pattern {node} (mark : isTemplate t node) :
    Accounts t (Pattern.Linker.rules t D) node :=
  BooleanTokens.Proofs.accounts_pattern mark

namespace BooleanTokens

theorem accounts_withPatterns {node} (mark : isTemplate t node) :
    Accounts t (withPatterns t D) node :=
  Proofs.accounts_withPatterns mark

theorem Meaning.map {n d : Nat} {Γ : Ctx n d} {a : Ty n} {b : Term w.frag Γ a} {e}
    (h : Meaning t w.frame Γ e a b) (f : Extension w v) :
    Meaning t v.frame Γ e a (b.map f.hom) :=
  Proofs.meaning_map f h

/-- Every quoted expression, including a child of a replacement under
binders, satisfies its token's logical law in the current model. -/
theorem lowered {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {text : String} {a : Ty ps.length} {b : Term w.frag Γ a}
    (hr : w.rules = some (withPatterns t D)) (h : Lowers w ns ps ls Γ (.backend text) a b.erase) :
    Meaning t w.frame Γ (.backend text) a b :=
  Proofs.lowered hr h

/-- Read the canonical symbol and token directly from the original source
occurrence. No equation or checker result is assumed at that site. -/
theorem linked_infix {inputs owner dst p fx text}
    (b : DevelopmentWith (withPatterns t D) D inputs)
    (src : InSources inputs owner (.directive (.termRep dst .function p [] (.operator fx text))))
    (selected : t == dst) : Implements t b.world owner p text :=
  Proofs.linked_infix b src selected

end BooleanTokens
end Silmaril.Logic.Lem.Directives.Linker
