module

public import Silmaril.Logic.Lem.Elaboration.Signature.Defs
public import Silmaril.Logic.Lem.TupleShape.Thms

/-! # Keys from the original grouping of Lem type annotations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Shape
open Core (Ty)

/-- Read each component at its own source position. An ordinary carrier
is sufficient by itself only when the grouping is unique. -/
inductive TypeOf (ns : Namespace) (ps : List String) : Surface.TypeNode → Ty ps.length → Prop where
  | clear {t a} : TypeIn ns ps t a → TupleShape.clear a → TypeOf ns ps t a
  | paren {t a} : TypeOf ns ps t.val a → TypeOf ns ps (.paren t) a
  | arrow {t u a b} : TypeOf ns ps t.val a → TypeOf ns ps u.val b → TypeOf ns ps (.arrow t u) (.arr a b)
  | list {p t a} : components p = ["list"] → TypeOf ns ps t.val a → TypeOf ns ps (.app p [t]) (.list a)
  | tuple {ts : List Surface.Ty} (ks : Fin ts.length → Ty ps.length) :
      2 ≤ ts.length → (∀ i, TypeOf ns ps (ts.get i).val (ks i)) →
      TypeOf ns ps (.tuple ts) (TupleShape.tuple (List.ofFn ks))

/-- Check a proposed key against its actual carrier before any use. -/
def pack {n} {R : Ty n → Prop} (a : Ty n) (k : Ty n) (h : R k) :
    Option {x : TupleShape.Key a // R x.val} :=
  if ok : TupleShape.Valid k ∧ TupleShape.lower k = a then some ⟨⟨k, ok⟩, h⟩ else none

def clearType (ns : Namespace) (ps : List String) (fuel : Nat) (t : Surface.Ty) :
    Option {a // TypeOf ns ps t.val a} := do
  let ⟨a, h⟩ ← (lowerTypeIn ns ps fuel t).toOption
  if hc : TupleShape.clear a then return ⟨a, .clear h hc⟩ else none

def typeKeys (ns : Namespace) (ps : List String) :
    Nat → (t : Surface.Ty) → Option {a // TypeOf ns ps t.val a}
  | 0, _ => none
  | fuel+1, ⟨span, t⟩ =>
    let go := typeKeys ns ps fuel
    match t with
    | .paren t => do
      let ⟨k, h⟩ ← go t
      return ⟨k, .paren h⟩
    | .arrow t u => do
      let ⟨a, h⟩ ← go t
      let ⟨b, g⟩ ← go u
      return ⟨.arr a b, .arrow h g⟩
    | .tuple ts =>
      if width : 2 ≤ ts.length then do
        let xs ← (gather (fun i : Fin ts.length =>
          (go (ts.get i)).elim (reject span "unknown tuple grouping") Except.ok)).toOption
        let ks := fun i => (xs i).val
        return ⟨_, .tuple ks width (fun i => (xs i).property)⟩
      else none
    | .app p [u] =>
      if h : components p = ["list"] then do
        let ⟨a, g⟩ ← go u
        return ⟨.list a, .list h g⟩
      else clearType ns ps (fuel+1) ⟨span, .app p [u]⟩
    | t => clearType ns ps (fuel+1) ⟨span, t⟩

def annotation (ns : Namespace) (ps : List String) (fuel : Nat) (t : Surface.Ty) (a : Ty ps.length) :
    Option {x : TupleShape.Key a // TypeOf ns ps t.val x.val} := do
  let ⟨k, h⟩ ← typeKeys ns ps fuel t
  pack a k h

/-- Reuse the type derivation from the signature check whenever grouping
is uniquely determined. Avoid a second pass over ordinary library types. -/
def specification {ns : Namespace} {s : Surface.Scheme} {sig : Signature} (fuel : Nat)
    (h : SpecifiesIn ns s sig) :
    Option {x : Scheme sig.scheme // TypeOf ns sig.params s.body.val x.val} :=
  if clear : TupleShape.clear sig.result then
    some ⟨TupleShape.ofClear _ clear, .clear h.2.2 clear⟩
  else annotation ns sig.params fuel s.body sig.result

end Silmaril.Logic.Lem.Elaboration.Shape
