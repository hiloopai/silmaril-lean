module

public import Silmaril.Logic.Lem.Datatype.Source.Types.Defs

/-! # Evidence-producing elaboration of type applications -/

public section
namespace Silmaril.Logic.Lem.Datatype.Source
open Core
open Elaboration (Key components Check reject)

/-- Traverse in declaration order, retaining evidence indexed by the original slot. -/
def collect : {k : Nat} → {A : Fin k → Type} →
    ((i : Fin k) → Check (A i)) → Check ((i : Fin k) → A i)
  | 0, _, _ => .ok fun i => i.elim0
  | _+1, _, f => do
    let x ← f 0
    let xs ← collect (fun i => f i.succ)
    return Fin.cases x xs

def lowerLength (p : Profile) : (x : Surface.Length) → Check {a // LengthOf p x.val a}
  | ⟨s, .var x⟩ =>
    if h : p.lengths.idxOf x < p.lengths.length then
      let i : Fin p.lengths.length := ⟨_, h⟩
      have e : p.lengths.get i = x := List.getElem_idxOf h
      .ok ⟨.var i, e ▸ LengthOf.var i⟩
    else reject s s!"unbound length variable {x}"
  | ⟨_, .const n⟩ => .ok ⟨.lit n, .const n⟩
  | ⟨_, .paren x⟩ => do
    let ⟨a, ha⟩ ← lowerLength p x
    return ⟨a, .paren ha⟩
  | ⟨_, .plus x y⟩ => do
    let ⟨a, ha⟩ ← lowerLength p x
    let ⟨b, hb⟩ ← lowerLength p y
    return ⟨.add a b, .plus ha hb⟩
  | ⟨_, .times x y⟩ => do
    let ⟨a, ha⟩ ← lowerLength p x
    let ⟨b, hb⟩ ← lowerLength p y
    return ⟨.mul a b, .times ha hb⟩
termination_by x => sizeOf x

variable {E : Env} {p : Profile}

private def asType {x : Surface.Ty} : {a // Forms E p x.val a} →
    Check {t // Forms E p x.val (.ty t)}
  | ⟨.ty t, h⟩ => .ok ⟨t, h⟩
  | ⟨.length _, _⟩ => reject x.span "expected a type, got a length"

private def fits (q : Profile) (xs : List (Arg p)) : Decidable (Arg.Fits xs q) :=
  decidable_of_iff
    (xs.map Arg.kind = q.order ∧ (Arg.types xs).length = q.types.length ∧
      (Arg.lengths xs).length = q.lengths.length)
    ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩, fun h => ⟨h.order,h.types,h.lengths⟩⟩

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
      let ⟨a, ha⟩ ← lowerLength p x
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
        letI := fits e.params args
        if ok : Arg.Fits args e.params then
          return ⟨.ty (Arg.expand e args ok), .app h (fun i => (actual i).property) ok⟩
        else reject s s!"wrong argument kinds or arity for {repr (components path)}"
    | _ => reject s "expected a fully specified Lem type"

def lowerType (E : Env) (p : Profile) (x : Surface.Ty) (fuel := 256) :
    Check {t // Forms E p x.val (.ty t)} :=
  lowerArg E p fuel x >>= asType

end Silmaril.Logic.Lem.Datatype.Source
