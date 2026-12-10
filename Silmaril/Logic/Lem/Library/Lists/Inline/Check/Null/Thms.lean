module

public import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Null.Defs
import Silmaril.Proofs.Logic.Lem.Library.Lists.Inline.Check.Null

/-! # Check the saved equality implementation and the actual list comparison -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Inline.Check
open Core Elaboration Literal
variable {w : World} {k : Key}

theorem selected (hw : w.rules.isSome) (f : Factory w k) (e : Equality w) (eq : Closed w.frag methodTy)
    (rest : Closed w.frag restTy) (he : @Term.value _ w.types _ _ w.runtime eq = e.value)
    (hf : @Term.value _ w.types _ _ w.runtime (withFirst w eq rest) = f.value) :
    @Term.value _ w.types _ _ w.runtime (selectedEq f) = @Term.value _ w.types _ _ w.runtime (atList e) :=
  Proofs.selected hw f e eq rest he hf

theorem nullSteps (p : NullImports w) (hw : w.rules.isSome) (g : Empty w) (e : Equality w)
    (hg : @Term.value _ w.types _ _ w.runtime (p.source hw) = g.value)
    (he : @Term.value _ w.types _ _ w.runtime (p.structural hw) = e.value)
    (eq : Closed w.frag (Basic.cmpTy elt.list))
    (h : @Term.value _ w.types _ _ w.runtime eq = @Term.value _ w.types _ _ w.runtime (atList e)) :
    Evidence w.frame g.term (null w.lists eq) :=
  Proofs.nullSteps p hw g e hg he eq h

/-- The keys are suggestions from the active class inventory. Every
selected factory must have the pinned scheme and its first method
must compute structural equality.
The replacement must actually use that factory at the list type. -/
def nullAt (w : World) (p : NullImports w) (factories : List Key) : Directives.Linker.VerifierAt w :=
  fun key _ _ found b =>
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
        tryEq (atList e) rfl <|> factories.findSome? fun k => do
          let d ← resolve w k (eqClass.dict elt)
          let rest ← rest? w k
          let check (eq : Closed w.frag methodTy) (h : eq.value w.runtime = e.value) := do
            let ⟨hf⟩ ← d.check w.symbolEq (withFirst w eq rest)
            tryEq (selectedEq d) (selected hw d e eq rest h hf)
          check e.term e.denotes <|> check (p.structural hw) he
      else none
    else none

end Silmaril.Logic.Lem.Library.Lists.Inline.Check
