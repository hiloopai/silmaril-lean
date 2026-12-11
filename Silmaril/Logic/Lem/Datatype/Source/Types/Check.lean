module

public import Silmaril.Logic.Lem.Datatype.Source.Types.Defs
public import Silmaril.Logic.Lem.Core.Curried.Defs

/-! # Evidence-producing elaboration of type applications -/

public section
namespace Silmaril.Logic.Lem.Datatype.Source
open Core
open Elaboration (components Check reject)

/-- Traverse in declaration order, retaining evidence indexed by the original slot. -/
@[expose] def collect : {k : Nat} → {A : Fin k → Type} →
    ((i : Fin k) → Check (A i)) → Check ((i : Fin k) → A i)
  | 0, _, _ => .ok fun i => i.elim0
  | _+1, _, f => do
    let x ← f 0
    let xs ← collect (fun i => f i.succ)
    return consArg x xs

/-- The same first diagnostic or dependent tuple as the ordinary linker traversal. -/
theorem collect_eq_gather {k : Nat} {A : Fin k → Type} (f : (i : Fin k) → Check (A i)) :
    collect f = Elaboration.gather f := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [collect, Elaboration.gather, ih, consArg_eq_cases]

variable {E : Env} {p : Profile}

private def asType {x : Surface.Ty} : {a // Forms E p x.val a} →
    Check {t // Forms E p x.val (.ty t)}
  | ⟨.ty t, h⟩ => .ok ⟨t, h⟩
  | ⟨.length _, _⟩ => reject x.span "expected a type, got a length"

def lowerArg (E : Env) (p : Profile) :
    Nat → (x : Surface.Ty) → Check {a // Forms E p x.val a}
  | 0, x => reject x.span "type nesting limit reached"
  | k+1, ⟨s, t⟩ =>
    match t with
    | .var x =>
      if h : p.types.idxOf x < p.types.length then
        let i : Fin p.types.length := ⟨_, h⟩
        have e : p.types.get i = x := List.getElem_idxOf h
        .ok ⟨.ty (.param i), e ▸ Forms.var i⟩
      else reject s s!"unbound type variable {x}"
    | .length x => do
      let ⟨a, ha⟩ ← Numeric.Source.length p.lengths x
      return ⟨.length a, .length ha⟩
    | .paren x => do
      let ⟨a, ha⟩ ← lowerArg E p k x
      return ⟨a, .paren ha⟩
    | .arrow x y => do
      let ⟨a, ha⟩ ← asType (← lowerArg E p k x)
      let ⟨b, hb⟩ ← asType (← lowerArg E p k y)
      return ⟨.ty (.arr a b), .arrow ha hb⟩
    | .tuple (x :: y :: xs) => do
      let ⟨a, ha⟩ ← asType (← lowerArg E p k x)
      let ⟨b, hb⟩ ← asType (← lowerArg E p k y)
      let rest ← collect fun i => lowerArg E p k (xs.get i) >>= asType
      return ⟨.ty (product a b (List.ofFn fun i => (rest i).val)),
        .tuple ha hb (fun i => (rest i).property)⟩
    | .app path xs =>
      match h : E.visible.lookup (components path) with
      | none => reject s s!"unknown type {repr (components path)}"
      | some e => do
        let actual ← collect fun i => lowerArg E p k (xs.get i)
        let args := List.ofFn fun i => (actual i).val
        if ok : Arg.Fits args e.params then
          return ⟨.ty (Arg.expand e args ok), .app h (fun i => (actual i).property) ok⟩
        else reject s s!"wrong argument kinds or arity for {repr (components path)}"
    | _ => reject s "expected a fully specified Lem type"

def lowerType (E : Env) (p : Profile) (x : Surface.Ty) (fuel := 256) :
    Check {t // Forms E p x.val (.ty t)} :=
  lowerArg E p fuel x >>= asType

/-- Each ordinary argument keeps the grouping of its own source slot.
The symbolic representation must agree before any lengths are chosen. -/
private def atType {x} (t : p.Ty) (v : {k // KeyOf E p x k}) :
    Option {k : TupleShape.Symbolic.Key t // KeyOf E p x k.val} :=
  if ok : TupleShape.Symbolic.Valid v.val ∧ TupleShape.Symbolic.lower v.val = t then
    some ⟨⟨v.val, ok⟩, v.property⟩
  else none

def readKey (E : Env) (p : Profile) :
    Nat → (x : Surface.Ty) → Option {k // KeyOf E p x.val k}
  | 0, _ => none
  | fuel+1, ⟨span, x⟩ =>
    let child := readKey E p fuel
    match x with
    | .paren y => (child y).map fun v => ⟨v.val, .paren v.property⟩
    | .arrow y z => do
      let a ← child y
      let b ← child z
      return ⟨_, .arrow a.property b.property⟩
    | .tuple xs =>
      if width : 2 ≤ xs.length then do
        let ks ← (collect fun i : Fin xs.length =>
          (child (xs.get i)).elim (reject span "unknown tuple slot") Except.ok).toOption
        return ⟨_, .tuple (fun i => (ks i).val) width (fun i => (ks i).property)⟩
      else none
    | .app path xs =>
      match h : E.visible.lookup (components path) with
      | none => none
      | some e => do
        let key ← e.grouping
        let actual ← (collect fun i : Fin xs.length => lowerArg E p fuel (xs.get i)).toOption
        let args := fun i => (actual i).val
        if ok : Arg.Fits (List.ofFn args) e.params then
          if width : e.params.types.length = (Elaboration.Shape.slots xs).length then do
            let ks ← (collect fun i : Fin e.params.types.length =>
              let t := Template.arguments (Arg.types (List.ofFn args)) (i.cast ok.types.symm)
              let y := (Elaboration.Shape.slots xs).get (i.cast width)
              ((child y).bind (atType t)).elim (reject y.span "unknown alias argument grouping") Except.ok).toOption
            return ⟨_, .app args ok width (fun i => (ks i).val) h key.property
              (fun i => (actual i).property) (fun i => (ks i).property)⟩
          else none
        else none
    | atom => do
      let ⟨t, formed⟩ ← (lowerType E p ⟨span, atom⟩ (fuel+1)).toOption
      if clear : TupleShape.clear (t.erase Adapter.anchor) then return ⟨t, .clear formed clear⟩ else none

def freeze (x : Surface.Ty) (t : p.Ty) (formed : Forms E p x.val (.ty t)) :
    Check {k // Frozen E p x.val t k} :=
  if clear : TupleShape.clear (t.erase Adapter.anchor) then
    .ok ⟨none, TupleShape.Symbolic.ofClear t clear, .inr ⟨rfl, clear, rfl⟩, .clear formed clear⟩
  else
    match (readKey E p 256 x).bind (atType t) with
    | some k => .ok ⟨some k.val, k.val, .inl rfl, k.property⟩
    | none => reject x.span "unknown tuple grouping for type abbreviation"

end Silmaril.Logic.Lem.Datatype.Source
