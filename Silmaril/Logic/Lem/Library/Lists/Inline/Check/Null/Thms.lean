module

public import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Null.Defs
import Silmaril.Proofs.Logic.Lem.Library.Lists.Inline.Check.Null

/-! # Check the saved equality implementation and the actual list comparison -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Inline.Check
open Core Elaboration Literal
variable {w : World} {k : Key}

theorem selected (hw : w.rules.isSome) (f : Factory w k) (e : Equality w) (ne : Inequality w)
    (hf : @Term.value _ w.types _ _ w.runtime (defaultEq e ne) = f.value) :
    @Term.value _ w.types _ _ w.runtime (selectedEq f) = @Term.value _ w.types _ _ w.runtime (atList e) :=
  Proofs.selected hw f e ne hf

theorem nullSteps (p : NullImports w) (hw : w.rules.isSome) (g : Empty w) (e : Equality w)
    (hg : @Term.value _ w.types _ _ w.runtime (p.source hw) = g.value)
    (he : @Term.value _ w.types _ _ w.runtime (p.structural hw) = e.value)
    (eq : Closed w.frag (Basic.cmpTy elt.list))
    (h : @Term.value _ w.types _ _ w.runtime eq = @Term.value _ w.types _ _ w.runtime (atList e)) :
    Evidence w.frame g.term (null w.lists eq) :=
  Proofs.nullSteps p hw g e hg he eq h

/-- The keys are suggestions from the active class inventory. Every
selected factory must have exactly the pinned scheme and stored methods.
The replacement must actually use that factory at the list type. -/
def nullAt (w : World) (p : NullImports w) (factories : List Key)
    (key : Key) (sig : Signature) (sym : w.frag.Const sig.scheme)
    (found : w.lookup key = some ⟨sig.scheme, sym⟩) (b : Body w.frag sig.scheme) :
    Option (PLift (@Term.value _ w.types _ _ w.runtime b = w.runtime _ sym)) :=
  if hk : key = ["List", "null"] then
    if hw : w.rules.isSome then do
      let g ← resolve w ["List", "null"] (elt.list.arr .bool)
      let ⟨hg⟩ ← g.check w.symbolEq (p.source hw)
      let e ← resolve w Basic.Op.structural.key (Basic.cmpTy elt)
      let ⟨he⟩ ← e.check w.symbolEq (p.structural hw)
      letI := w.types
      let tryEq (eq : Closed w.frag (Basic.cmpTy elt.list)) (h : eq.value w.runtime = (atList e).value w.runtime) :=
        let t := g.byEvidence _ (nullSteps p hw g e hg he eq h)
        matchBody w.symbolEq (hk ▸ found) b t
      tryEq (atList e) rfl <|> do
        let ne ← resolve w ["Basic_classes", "unsafe_structural_inequality"] (Basic.cmpTy elt)
        factories.findSome? fun k => do
          let d ← resolve w k (eqClass.dict elt)
          let ⟨h⟩ ← d.check w.symbolEq (defaultEq e ne)
          tryEq (selectedEq d) (selected hw d e ne h)
    else none
  else none

end Silmaril.Logic.Lem.Library.Lists.Inline.Check
