module

public import Silmaril.Logic.Lem.Numeric.Vector.Defs
public import Silmaril.Logic.Lem.Elaboration.Signature.Defs

/-! # Explicit mixed-kind signatures in Lem's initial type namespace -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source

open Core (NumExpr)
open Elaboration (Check reject components)

/-- Read the source tree under a named numeric environment. -/
def lengthValue (env : String → Nat) : Surface.LengthNode → Nat
  | .var x => env x
  | .const v => v
  | .paren n => lengthValue env n.val
  | .plus x y => lengthValue env x.val + lengthValue env y.val
  | .times x y => lengthValue env x.val * lengthValue env y.val

def rangeHolds (env : String → Nat) : Surface.RangeConstraint → Prop
  | .fixed x y => lengthValue env x.val = lengthValue env y.val
  | .bounded x y => lengthValue env x.val ≥ lengthValue env y.val

inductive LengthOf (ns : List String) : Surface.LengthNode → NumExpr ns.length → Prop
  | var (i : Fin ns.length) : LengthOf ns (.var (ns.get i)) (.var i)
  | lit (v) : LengthOf ns (.const v) (.lit v)
  | paren {x a} : LengthOf ns x.val a → LengthOf ns (.paren x) a
  | add {x y a b} : LengthOf ns x.val a → LengthOf ns y.val b → LengthOf ns (.plus x y) (.add a b)
  | mul {x y a b} : LengthOf ns x.val a → LengthOf ns y.val b → LengthOf ns (.times x y) (.mul a b)

def length (ns : List String) : (x : Surface.Length) → Check {a // LengthOf ns x.val a}
  | ⟨sp, .var x⟩ =>
    if h : ns.idxOf x < ns.length then
      let i := (⟨ns.idxOf x, h⟩ : Fin ns.length)
      have e : ns.get i = x := List.getElem_idxOf h
      .ok ⟨.var i, e ▸ LengthOf.var i⟩
    else reject sp s!"unbound length variable ''{x}"
  | ⟨_, .const v⟩ => .ok ⟨.lit v, .lit v⟩
  | ⟨_, .paren x⟩ => do
    let ⟨a, ha⟩ ← length ns x
    return ⟨a, .paren ha⟩
  | ⟨_, .plus x y⟩ => do
    let ⟨a, ha⟩ ← length ns x
    let ⟨b, hb⟩ ← length ns y
    return ⟨.add a b, .add ha hb⟩
  | ⟨_, .times x y⟩ => do
    let ⟨a, ha⟩ ← length ns x
    let ⟨b, hb⟩ ← length ns y
    return ⟨.mul a b, .mul ha hb⟩

inductive RangesOf (ns : List String) :
    List Surface.RangeConstraint → List (Constraint ns.length) → Prop
  | nil : RangesOf ns [] []
  | fixed {x y a b rs cs} : LengthOf ns x.val a → LengthOf ns y.val b → RangesOf ns rs cs →
      RangesOf ns (.fixed x y :: rs) (.eq a b :: cs)
  | bounded {x y a b rs cs} : LengthOf ns x.val a → LengthOf ns y.val b → RangesOf ns rs cs →
      RangesOf ns (.bounded x y :: rs) (.le b a :: cs)

def ranges (ns : List String) :
    (rs : List Surface.RangeConstraint) → Check {cs // RangesOf ns rs cs}
  | [] => .ok ⟨[], .nil⟩
  | .fixed x y :: rs => do
    let ⟨a, ha⟩ ← length ns x
    let ⟨b, hb⟩ ← length ns y
    let ⟨cs, hc⟩ ← ranges ns rs
    return ⟨.eq a b :: cs, .fixed ha hb hc⟩
  | .bounded x y :: rs => do
    let ⟨a, ha⟩ ← length ns x
    let ⟨b, hb⟩ ← length ns y
    let ⟨cs, hc⟩ ← ranges ns rs
    return ⟨.le b a :: cs, .bounded ha hb hc⟩

structure Params where
  types : List String
  sizes : List String

def partition (ps : List Surface.Param) : Params where
  types := ps.filterMap fun p => match p with | .ty x => some x.val | _ => none
  sizes := ps.filterMap fun p => match p with | .length x => some x.val | _ => none

abbrev Params.Ty (p : Params) := Numeric.Ty p.types.length p.sizes.length

inductive TypeOf (ps : Params) : Surface.TypeNode → ps.Ty → Prop
  | ordinary {t a} : Elaboration.TypeOf ps.types t a → TypeOf ps t (Ty.ofCore .param a)
  | bit {p} : components p = ["bit"] → TypeOf ps (.app p []) .bit
  | list {p t a} : components p = ["list"] → TypeOf ps t.val a → TypeOf ps (.app p [t]) (.list a)
  | vector {p t sp w a v} : components p = ["vector"] → TypeOf ps t.val a → LengthOf ps.sizes w.val v →
      TypeOf ps (.app p [t, ⟨sp, .length w⟩]) (.vector a v)
  | prod {t u a b} : TypeOf ps t.val a → TypeOf ps u.val b → TypeOf ps (.tuple [t, u]) (.prod a b)
  | arr {t u a b} : TypeOf ps t.val a → TypeOf ps u.val b → TypeOf ps (.arrow t u) (.arr a b)
  | paren {t a} : TypeOf ps t.val a → TypeOf ps (.paren t) a

def ordinaryType (ps : Params) (fuel : Nat) (t : Surface.Ty) : Check {a // TypeOf ps t.val a} := do
  let ⟨a, h⟩ ← Elaboration.lowerType ps.types fuel t
  return ⟨Ty.ofCore .param a, .ordinary h⟩

def lowerType (ps : Params) : Nat → (t : Surface.Ty) → Check {a // TypeOf ps t.val a}
  | 0, t => reject t.span "type depth exhausted"
  | fuel+1, ⟨sp, t⟩ =>
    match t with
    | .app p [] =>
      if h : components p = ["bit"] then .ok ⟨.bit, .bit h⟩
      else ordinaryType ps (fuel+1) ⟨sp, .app p []⟩
    | .var x => ordinaryType ps (fuel+1) ⟨sp, .var x⟩
    | .app p [t] =>
      if h : components p = ["list"] then do
        let ⟨a, ha⟩ ← lowerType ps fuel t
        return ⟨.list a, .list h ha⟩
      else reject sp "expected list with one type argument"
    | .app p [t, ⟨_, .length w⟩] =>
      if h : components p = ["vector"] then do
        let ⟨a, ha⟩ ← lowerType ps fuel t
        let ⟨v, hv⟩ ← length ps.sizes w
        return ⟨.vector a v, .vector h ha hv⟩
      else reject sp "unknown sized constructor"
    | .paren t => do
      let ⟨a, ha⟩ ← lowerType ps fuel t
      return ⟨a, .paren ha⟩
    | .tuple [t, u] => do
      let ⟨a, ha⟩ ← lowerType ps fuel t
      let ⟨b, hb⟩ ← lowerType ps fuel u
      return ⟨.prod a b, .prod ha hb⟩
    | .arrow t u => do
      let ⟨a, ha⟩ ← lowerType ps fuel t
      let ⟨b, hb⟩ ← lowerType ps fuel u
      return ⟨.arr a b, .arr ha hb⟩
    | _ => reject sp "unsupported type, kind or arity"

structure Signature where
  params : Params
  scheme : Scheme params.types.length params.sizes.length

def Specifies (s : Surface.Scheme) (sig : Signature) : Prop :=
  let q := s.quant.getD ⟨[], [], []⟩
  q.classes = [] ∧ sig.params = partition q.params ∧
    sig.params.types.Nodup ∧ sig.params.sizes.Nodup ∧
    RangesOf sig.params.sizes q.ranges sig.scheme.ranges ∧ TypeOf sig.params s.body.val sig.scheme.body

def signature (fuel : Nat) (s : Surface.Scheme) : Check {sig // Specifies s sig} :=
  let q := s.quant.getD ⟨[], [], []⟩
  let ps := partition q.params
  if h : q.classes = [] then
    if ok : ps.types.Nodup ∧ ps.sizes.Nodup then do
      let ⟨cs, hc⟩ ← ranges ps.sizes q.ranges
      let ⟨a, ha⟩ ← lowerType ps fuel s.body
      return ⟨⟨ps, cs, a⟩, h, rfl, ok.1, ok.2, hc, ha⟩
    else reject s.body.span "duplicate quantified parameter"
  else reject s.body.span "class obligations require dictionary elaboration"

end Silmaril.Logic.Lem.Numeric.Source
