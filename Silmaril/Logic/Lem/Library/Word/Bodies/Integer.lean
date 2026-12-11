module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Compiled
public import Silmaril.Logic.Lem.Library.Word.Bodies.View
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

/-! # Reading a signed bit sequence with the release definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Elaboration Shallow
open Classes.Adapter (numeralClass conversion conversionKey)

set_option maxRecDepth 60000
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)

abbrev int : Ty 0 := Scalar.integer
abbrev signedBits : Ty 0 := .prod .bool bits
abbrev auxTy := int.arr (bits.arr int)

def Site.scalarTerm {s : Representation.Shapes (Scalar.types base)} {t} (d : Site s t)
    (e : Scalar.External) {n l} {Γ : Ctx n l} : Term d.world.frag Γ e.ty :=
  letI := Scalar.types base
  let i := includeThrough ((lib s t).includes (w := d.world) d.enabled d.types)
    (Library.Adapter.ownBasis t base)
  e.term.map (Hom.left.comp i.hom)

/-- Replace the inventory with the one instance used in the next binding.
Already checked bodies retain the selector and conversion they resolved. -/
def Site.numeral {s : Representation.Shapes (Scalar.types base)} {t} (d : Site s t)
    (k : Scalar.Number) (key : Key) : Site s t :=
  let p : Classes.Profile := ⟨numeralClass, ⟨⟨0, k.ty⟩, []⟩, false⟩
  let cv := d.scalarTerm (.fromNumeral k) (Γ := Fin.elim0)
  let u : Body _ p.builder.lower := .app (.app ((Data.pair _ _).map d.world.data) cv) (.bool true)
  let z := d.add key u
  {z with world := {z.world with notes :=
    [(cls s t).note (w := z.world) z.enabled (.factory key p none),
     (cls s t).note (w := z.world) z.enabled (.cls numeralClass [conversion])]}}

def integerSite := (Compiled.withResizeBitSeq s t).numeral .integer (factory true)

/-- Typecheck the original binding, including patterns, with its name
bound to a local variable of the proposed type. Abstract only this name. -/
def functional {s : Representation.Shapes (Scalar.types base)} {t}
    (v : Site s t) (ns : Namespace) (b : Recursion.Source.Binding) (a : Ty 0) :
    Check (Body v.world.frag ⟨0, a.arr a⟩) := do
  let some (x,rhs) := bindingRhs b | reject b.body.span "expected a named recursive function"
  let u ← requireType (ps := []) rhs.span a
    (← synthWith v.world v.hook ns [] 80 [x.val] (Ctx.push Fin.elim0 a) rhs (some a))
  return .lam u.term

def aux := (binding? Text.integerFromBoolListAux "integerFromBoolListAux").get (by lem_rfl)

@[inline] def stepTerm := (success (functional (integerSite s t) (visible true) aux auxTy) (by lem_rfl)).val

def step : (Int → List Bool → Int) → Int → List Bool → Int :=
  (integerSite s t).eval (stepTerm s t)

/-- The identity seed is the source's empty-list case. Each cons supplies
one application of the checked functional. No recursion primitive is needed. -/
@[inline] def auxBody : Body (integerSite s t).world.frag ⟨0,auxTy⟩ :=
  let w := (integerSite s t).world
  let iter : Body w.frag ⟨0,(auxTy.arr auxTy).arr auxTy⟩ :=
    .lam (.lam (.lam (.app (.app
      (.app (.app (.app ((Core.Lists.foldr .bool auxTy).map w.lists)
        (.lam (.var 3))) (.lam (.lam (.var 1)))) (.var 0)) (.var 1)) (.var 0))))
  .app iter (stepTerm s t)

def accumulator : Int → List Bool → Int := (integerSite s t).eval (auxBody s t)

def withAccumulator := (integerSite s t).publish ["Word", "integerFromBoolListAux"] (auxBody s t)

@[inline] def readBitsBody := (success ((withAccumulator s t).check
  ((binding? Text.integerFromBoolList "integerFromBoolList").get (by lem_rfl))
  (signedBits.arr int) true) (by lem_rfl)).val

def readBits : Bool × List Bool → Int := (withAccumulator s t).eval (readBitsBody s t)

def withReadBits := (withAccumulator s t).publish ["Word", "integerFromBoolList"] (readBitsBody s t)

@[inline] def readSeqBody := (success ((withReadBits s t).check
  ((binding? Text.integerFromBitSeq "integerFromBitSeq").get (by lem_rfl))
  (seq.arr int) true) (by lem_rfl)).val

def readSeq : Den base seq → Int := (withReadBits s t).eval (readSeqBody s t)

end Silmaril.Logic.Lem.Library.Word.Bodies
