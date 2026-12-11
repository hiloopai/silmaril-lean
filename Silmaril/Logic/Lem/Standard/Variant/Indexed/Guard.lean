module

public import Silmaril.Logic.Lem.Standard.Variant.Indexed.Saved
public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Guard.Thms

/-! # Match operations of the two installed Standard layouts -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Variant.Indexed.Ground
open Core Datatype Datatype.Indexed.Ground Client Elaboration

variable {S : Datatype.Indexed.Schema} {P : Plan S.heads} (C : Checked P S.labels)
  (k : P.header.Index) (c : C.fields.group.Tag k)
  {t u ss vs} (d : Standard.Linked t ss) (e : Standard.Linked u vs)
  (A : Indexed.Exported d.development.world S) (B : Variant.Exported e.development.world (schema C))
  (same : Agrees S.header.old e.development.world.types d.development.world.types)

def tagAtWidth (ν : Sizes (S.heads (P.origin k)).numArity) : Ref d.development.world.frag 0 :=
  ⟨_, Indexed.link d A.layout _ (.op (P.origin k) (P.tags S.group k c) ν .test), (P.point k).args⟩

def payloadAtWidth (ν : Sizes (S.heads (P.origin k)).numArity) : Ref d.development.world.frag 0 :=
  ⟨_, Indexed.link d A.layout _ (.op (P.origin k) (P.tags S.group k c) ν .select), (P.point k).args⟩

def identifyView? (w : World) (head : TypeCtor) (ν : Sizes head.numArity)
    (ref : Sizes head.numArity → Ref w.frag 0) (z : Ref w.frag 0) : Option (PLift (z = ref ν)) :=
  match z.type with
  | .arr a _ => identifyAt? w head ν ref z a
  | _ => none

def tagBinding : Binding d.development.world e.development.world (Names.plan same A.layout B.layout) :=
  let b := Binding.tag same A.layout B.layout k c (Indexed.imports d A.layout)
    (includeThrough (Variant.basis e) (Adapter.inclusion B.layout))
  { b with identify? := identifyView? _ _ (P.point k).widths (tagAtWidth C k c d A) }

def payloadBinding (args : C.fields.group.Slot k c → Shape P.names.length)
    (ok : ∀ j, (args j).types (object same A.layout B.layout) = field same A.layout B.layout k c j) :
    Guard.Selector d.development.world e.development.world (Names.plan same A.layout B.layout) :=
  let b := Guard.Selector.payload same A.layout B.layout k c (Indexed.imports d A.layout)
    (includeThrough (Variant.basis e) (Adapter.inclusion B.layout)) args ok
  { b with identify? := identifyView? _ _ (P.point k).widths (payloadAtWidth C k c d A) }

end Silmaril.Logic.Lem.Standard.Variant.Indexed.Ground
