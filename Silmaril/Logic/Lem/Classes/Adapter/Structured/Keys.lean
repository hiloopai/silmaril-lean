module

public import Silmaril.Logic.Lem.Elaboration.Shape.Expression

/-! # Grouping retained by an unsigned structured parameter -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Structured
open Core
variable {n : Nat}

/-- A name or wildcard cannot choose an ambiguous grouping. For a
tuple the written number of components is decisive, including when
the last component is itself a product. One list element may suggest
a key. The pattern checker must still check every element at it. -/
inductive Written : Surface.Pattern → Ty n → Prop where
  | clear {p a} : TupleShape.clear a → Written p a
  | paren {l p a} : Written p a → Written ⟨l, .paren p⟩ a
  | alias {l p x a} : Written p a → Written ⟨l, .alias p x⟩ a
  | tuple {l ps} (ks : Fin ps.length → Ty n) : 2 ≤ ps.length →
      (∀ i, Written (ps.get i) (ks i)) → Written ⟨l, .tuple ps⟩ (TupleShape.tuple (List.ofFn ks))
  | list {l ps p a} : p ∈ ps → Written p a → Written ⟨l, .list ps⟩ (.list a)
  | cons {l p q a} : Written p a → Written ⟨l, .cons p q⟩ (.list a)
  | tail {l p q a} : Written q (.list a) → Written ⟨l, .cons p q⟩ (.list a)

/-- Split products using the same arities as the shared arm reader.
The enclosing scheme check also requires validity and exact lowering. -/
def domain : Nat → (p : Surface.Pattern) → Ty n → Option {k : Ty n // Written p k}
  | 0, _, _ => none
  | fuel+1, p, a =>
    if h : TupleShape.clear a then some ⟨a, .clear h⟩
    else match p, a with
    | ⟨_, .paren p⟩, a => (domain fuel p a).map fun k => ⟨k.val, .paren k.property⟩
    | ⟨_, .alias p _⟩, a => (domain fuel p a).map fun k => ⟨k.val, .alias k.property⟩
    | ⟨l, .tuple ps⟩, a => do
      let ds ← Elaboration.Shape.split ps.length a
      if ok : 2 ≤ ps.length ∧ ps.length = ds.length then
        let read := fun i : Fin ps.length =>
          match domain fuel (ps.get i) (ds.get (i.cast ok.2)) with
          | none => Elaboration.reject l "unknown parameter grouping"
          | some k => .ok k
        let keys ← (Elaboration.gather read).toOption
        return ⟨_, .tuple (fun i => (keys i).val) ok.1 (fun i => (keys i).property)⟩
      else none
    | ⟨_, .list ps⟩, .list a =>
      ps.attach.findSome? fun p => (domain fuel p.val a).map fun k => ⟨_, .list p.property k.property⟩
    | ⟨_, .cons p q⟩, .list a =>
      ((domain fuel p a).map fun k => ⟨_, .cons k.property⟩) <|> do
        let ⟨.list b, hb⟩ ← domain fuel q (.list a) | none
        return ⟨.list b, .tail hb⟩
    | _, _ => none

end Silmaril.Logic.Lem.Classes.Adapter.Structured
