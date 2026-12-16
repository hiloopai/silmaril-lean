module

public import Silmaril.Prelude.CReflect.Typed
public import Silmaril.Prelude.LayoutTree.Traversal.Defs

/-! # Physical projections at semantic indices -/

@[expose] public section
namespace Silmaril.CReflect

open LayoutTree (Tree)
variable {ι : Type} {t : Tree ι} {s : Slots} {sh : Shape} {k : CLayout.Kind} {p : Profile}

/-- Relative to the original root. Packing anywhere on the path weakens the
alignment guarantee, without changing the node's intrinsic layout. -/
structure Projection (ι : Type) where
  node : Tree ι
  path : List Nat := []
  offset : Nat := 0
  packed : Bool := false

def Projection.effective (x : Projection ι) : Layout :=
  CLayout.effective x.packed x.node.layout

def Projection.inside (inner outer : Projection ι) : Projection ι :=
  ⟨inner.node, outer.path ++ inner.path, outer.offset + inner.offset, outer.packed || inner.packed⟩

def Projection.Fits (x : Projection ι) (l : Layout) : Prop :=
  x.offset + x.node.layout.size ≤ l.size ∧ x.effective.align ∣ x.offset ∧ x.effective.align ∣ l.align

def Group.project (g : Group k s t) (i : s.Index) : Projection ι :=
  ⟨g.member i, [(s.toFin i).val], g.placement.offset (s.toFin i), g.packed⟩

def Product.project (x : Product s t) (i : s.Index) : Projection ι :=
  match x with
  | .direct _ => { node := t }
  | .record g => g.project i

def Alternatives.field (a : Alternatives sh t) (v : sh.variants.Index) (i : (sh.fields v).Index) :
    Projection ι :=
  ((a.products v).project i).inside (a.group.project v)

/-- Stored semantic payload, if any. Enum alternatives have no physical arm. -/
def Binding.variant? : Binding sh t → sh.variants.Index → Option (Projection ι)
  | .record _, _ => some { node := t }
  | .union a, v => some (a.group.project v)
  | .tagged _ o a, v => some ((a.group.project v).inside (o.project 1))
  | .enum _, _ => none

def Binding.tag? : Binding sh t → Option (Projection ι)
  | .tagged _ o _ => some (o.project 0)
  | .enum _ => some { node := t }
  | _ => none

def Binding.field : Binding sh t → (v : sh.variants.Index) → (sh.fields v).Index → Projection ι
  | .record g, _, i => g.project i
  | .union a, v, i => a.field v i
  | .tagged _ o a, v, i => (a.field v i).inside (o.project 1)
  | .enum _, _, i => Fin.elim0 i

def Binding.fieldProvider : (b : Binding sh t) → b.Providers p →
    (v : sh.variants.Index) → (i : (sh.fields v).Index) → Provider ((sh.fields v).type i) ι p
  | .record _, r, _, i => r i
  | .union _, r, v, i => r.fields v i
  | .tagged .., r, v, i => r.2.fields v i
  | .enum _, _, _, i => Fin.elim0 i

/-- Choices below the root use the existing lazy DNF, independently of source ordinals. -/
abbrev Binding.flatten (_ : Binding sh t) : LayoutTree.TopUnion ι := t.flatten

end Silmaril.CReflect
