module

public import Silmaril.Prelude.CReflect.Defs

/-! # Bind declaration order and labels to the selected tree -/

@[expose] public section
namespace Silmaril.CReflect

open LayoutTree (Tree)
variable {ι : Type}

/-- Skip aggregate names while retaining all member names and nested storage. -/
def root : Tree ι → Tree ι
  | .named _ t => root t
  | t => t

/-- A member's outer label belongs to the enclosing declaration. -/
def child : Tree ι → Tree ι
  | .named _ t => t
  | t => t

def nameFits (name : String) : Tree ι → Prop
  | .named label _ => label = name
  | _ => True

/-- Exact physical grouping. The order and optional labels belong to the actual tree. -/
structure Group (kind : CLayout.Kind) (slots : Slots) (t : Tree ι) where
  packed : Bool
  members : Fin slots.count → Tree ι
  eq : root t = .record kind packed _ members
  names : ∀ j, nameFits (slots.name (slots.fromFin j)) (members j)

variable {s : Slots} {t : Tree ι} {k : CLayout.Kind}

def Group.member (g : Group k s t) (i : s.Index) : Tree ι :=
  child (g.members (s.toFin i))

def Group.placement (g : Group k s t) : CLayout.Layout s.count :=
  CLayout.aggregate k g.packed fun j => (g.members j).layout

/-- Unary union arms can store their argument directly. Other arms group fields. -/
inductive Product (s : Slots) (t : Tree ι) where
  | direct (one : s.count = 1)
  | record (group : Group .struct s t)

structure Alternatives (sh : Shape) (t : Tree ι) where
  group : Group .union sh.variants t
  products : (v : sh.variants.Index) → Product (sh.fields v) (group.member v)

/-- The tag and payload occupy distinct physical slots outside the semantic arms. -/
abbrev envelope (Tag : Type) : Slots :=
  .ofFin 2 (fun i => if i = 0 then "tag" else "payload") (fun i => if i = 0 then Tag else Unit)

/-- Positional evidence alone makes no assertion about the types stored in the slots. -/
inductive Binding : Shape → Tree ι → Type 1 where
  | record {T : Type} {fields : Slots} {t : Tree ι} (group : Group .struct fields t) :
      Binding (.record T fields) t
  | union {sh : Shape} {t : Tree ι} (arms : Alternatives sh t) : Binding sh t
  | tagged {sh : Shape} {t : Tree ι} (Tag : Type) (outer : Group .struct (envelope Tag) t)
      (arms : Alternatives sh (outer.member 1)) : Binding sh t
  | enum {variants : Slots} {t : Tree ι} (Code : Type) :
      Binding (.union variants (fun _ => .empty)) t

class HasBinding (T : Type) (ι : outParam Type) [HasShape T] [HasLayout T] [HasLayoutTree T ι] where
  binding : Binding (shapeOf T) (treeOf T)

class HasBindingIn {A : Type} (abi : A) (T : Type) (ι : outParam Type)
    [HasShape T] [HasLayoutIn abi T] [HasLayoutTreeIn abi T ι] where
  binding : Binding (shapeOf T) (treeIn abi T)

abbrev bindingOf (T : Type) [HasShape T] [HasLayout T] [HasLayoutTree T ι] [HasBinding T ι] :=
  HasBinding.binding (T := T) (ι := ι)

abbrev bindingIn {A : Type} (abi : A) (T : Type) [HasShape T] [HasLayoutIn abi T]
    [HasLayoutTreeIn abi T ι] [HasBindingIn abi T ι] := HasBindingIn.binding (abi := abi) (T := T) (ι := ι)

end Silmaril.CReflect
