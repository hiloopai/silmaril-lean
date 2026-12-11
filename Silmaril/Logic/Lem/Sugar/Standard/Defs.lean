module

public import Silmaril.Logic.Lem.Standard.Defs

/-! # Optional completion of refutable do patterns in the standard linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Standard
open Core Elaboration
open Silmaril.Logic.Lem.Standard (Prepared)

variable {t : Surface.Target} (p : Prepared t) (b : (D : TypeModel) → Basis D)

/-- Extend only the unnamed primitives. All declaration, expression
and premise rules, reservations and notes belong to the standard policy. -/
def extendBasis (r : Rules) : Rules :=
  { r with basis := fun D => (r.basis D).sum (b D) }

abbrev rules := extendBasis b p.rules

def original (r : Rules) {D : TypeModel} : Component r (extendBasis b r) D :=
  { Component.refl (D := D) r with primitives := Basis.left _ _ }

/-- Lift a certified inclusion through the same unnamed primitives.
This keeps both the host's notes and the supplied symbols. -/
def extendComponent {r s D} (i : Component r s D) :
    Component (extendBasis b r) (extendBasis b s) D where
  rules := i.rules
  declarationStep := i.declarationStep
  notes := i.notes
  primitives := ⟨fun k => Sum.map (i.primitives.hom k) id, by
    funext k x
    cases x with
    | inl x => exact congrFun (congrFun i.primitives.agrees k) x
    | inr _ => rfl⟩

/-- Recognize the root syntax only. Parentheses, ascriptions and
enclosing expressions belong to the host checker. -/
def isDo (src : Surface.Expr) : Bool := src.val matches .doBlock ..

/-- Complete do cases using the shared constructor, vector and string
views. All other forms and installations retain the supplied hooks. -/
def completeDo (miss : (b p.types).frag.Const arbitraryScheme) {r}
    (i : Component (rules p b) r p.types) (host : Hooks (some r) p.types) :
    Hooks (some r) p.types :=
  letI := p.types
  let base := (original b p.rules).trans i
  let cls : p.syntaxRules.target = (Classes.Adapter.rules t).target := rfl
  let body : p.coreRules.target = p.termRules.target := rfl
  let expr := p.expressionPart.trans base
  let syn := ((Component.left cls).trans (.right body)).trans expr
  let h₁ : p.viewRules.target = (Pattern.Linker.rulesWith p.patterns t p.types).target := rfl
  let h₂ : (p.viewRules.union _ h₁).target = (Adapter.standardRules t p.sets p.sugar).target := rfl
  let views := ((Component.left h₁).trans (.left h₂)).trans syn
  let sugar := (Component.right h₂).trans syn
  let h₃ : (Library.Adapter.rules t p.types).target =
      ((Library.Lists.rules t).union (Recursion.Source.policy t) rfl).target := rfl
  let lib := ((Component.left h₃).trans (.left body)).trans expr
  let ext := Adapter.hooks (p := p.sugar) (target := t) sugar.rules fun w hr hd =>
    let v := p.classViews (p.classPart.trans expr) lib views w hr hd
    let seed := includeThrough (sugar.includes hr hd) (Basis.onSelf (Adapter.seedModel p.sets))
    let extra := includeThrough (i.includes hr hd) (Basis.right (p.rules.basis p.types) (b p.types))
    let kit := Adapter.worldKit (views := p.sugar.views) w hr hd p.sets seed
    some {kit with observations := v.observations, views? := some ⟨v, rfl⟩,
                   arbitrary? := some (extra.hom _ miss)}
  { host with
    expressionGroup := fun w hr hd ns ps go ls Γ δ src hint group =>
      if isDo src then ext.expressionGroup w hr hd ns ps go ls Γ δ src hint group
      else host.expressionGroup w hr hd ns ps go ls Γ δ src hint group
    expression := fun w hr hd ns ps go ls Γ src hint =>
      if isDo src then ext.expression w hr hd ns ps go ls Γ src hint
      else host.expression w hr hd ns ps go ls Γ src hint }

/-- Add do completion to the standard hooks. -/
def adapter (miss : (b p.types).frag.Const arbitraryScheme) :
    Elaboration.Adapter (rules p b) p.types := fun r i =>
  completeDo p b miss i (p.adapter r ((original b p.rules).trans i))

/-- One choice per result carrier, independent of the pattern and the
enclosing locals. The caller must supply it explicitly. -/
def completion (choose : (a : HOL.Pointed) → a.carrier) :
    @Model p.types (single arbitraryScheme)
  | _, .fresh, δ => choose (δ 0)

def cases (choose : (a : HOL.Pointed) → a.carrier) :=
  letI := p.types
  let m := completion p choose
  adapter p (Basis.on m) ((Basis.onSelf m).hom _ .fresh)

end Silmaril.Logic.Lem.Sugar.Standard
