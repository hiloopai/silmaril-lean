module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Source
public import Silmaril.Logic.Lem.Directives.Readback.Check
public import Silmaril.Logic.Lem.ToIsabelle.Tuple.Imports

/-! # Inspect the Map printers separately from the interpretation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering
open Core Elaboration Literals
open Standard.VerifiedTargets (termKey?)

variable {t : Surface.Target} {ss : Sources} (d : Standard.Linked t ss)
abbrev Directive := Directives.Readback.Site d.development

def sites (k : Key) : List (Directive d) :=
  (Directives.Readback.selected d.development).filter fun s =>
    termKey? (.install s.scope s.decl s.pub) == some k

/-- Test the selected job, including the argument order of the update
format. For HOL4 any there must be no override. -/
def prints (name : String) : Bool :=
  let k := ["Map", name]
  match sites d k, printer? t k with
  | [s], some rule =>
    match s.decl.val with
    | .directive (.termRep _ .function _ xs rhs) => rule.accepts (xs.map (·.val)) rhs
    | _ => false
  | [], none => t == .hol && name == "any" &&
    !(d.development.files.jobs.any fun job => termKey? job == some k)
  | _, _ => false

def uncurryKey? : Option Key := do
  let [s] := sites d Quant.all.key | none
  let resolved ← (s.scope.visible.resolve s.decl.span ["uncurry"]).toOption
  return resolved.val

open Library.Lists.Inline.Check (resolve)
abbrev unTy := Ty.arr (n := 3) (.arr (.param 0) (.arr (.param 1) (.param 2)))
  (.arr (.prod (.param 0) (.param 1)) (.param 2))

/-- The unquoted operand of FEVERY must resolve in the saved lexical
scope and have the checked polymorphic pair-elimination body. -/
def uncurry? (k : Key) : Option {s : Library.Lists.Inline.Check.Symbol d.development.world k unTy //
    s.value = ToIsabelle.Tuple.operations d.development.world.types _ .uncurry} := do
  let w := d.development.world
  let v ← resolve w k unTy
  let u := ToIsabelle.Tuple.uncurry
  let ⟨e⟩ ← v.check w.symbolEq (u.val.map w.data)
  have on : w.rules.isSome := by rw [d.development.files.extension.rules_eq]; rfl
  return ⟨v, by
    let _ := w.types
    rw [← e, ← u.property w.types]
    funext δ; simp only [Term.value, Term.eval_map, w.dataLaw on]⟩

def printsType : Bool :=
  let tokens := (Directives.Readback.selected d.development).filterMap fun s =>
    match s.decl.val with
    | .directive (.typeRep _ id [] ⟨_, .backend text []⟩) =>
      if s.scope.visible.typeAt (components id) == some mapHead then some text else none
    | _ => none
  (mapToken t).any fun text => tokens == [text]

def printsUncurry : Bool :=
  let k := ["Tuple", "uncurry"]
  match sites d k with
  | [s] =>
    match s.decl.val with
    | .directive (.termRep _ .function _ [] rhs) =>
      (Printer.token "UNCURRY").accepts [] rhs && uncurryKey? d == some k && (uncurry? d k).isSome
    | _ => false
  | _ => false

/-- Printer evidence is deliberately separate from both semantic laws.
Isabelle's map_any and map_all are input abbreviations. -/
def printers : Bool :=
  printsType d && ["empty", "insert", "toSet", "all", "any"].all (prints d) &&
    (t == .isabelle || (t == .hol && printsUncurry d))

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering
