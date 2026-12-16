module

public import Silmaril.Prelude.PointerMeta.Shape
public import Silmaril.Prelude.CReflect.Typed

/-! # Consistency with the selected typed geometry -/

@[expose] public section
namespace Silmaril.PointerMeta

open CReflect LayoutTree

/-- Leaf classification is part of the schema, independent of its byte sizes. -/
class Leaves (ι : Type) where
  info : ι → Info

instance : Leaves ScalarABI.CScalar := ⟨scalar⟩

variable {ι : Type} [Leaves ι] {sh : Shape} {t : Tree ι} {p : Profile}

abbrev tagType? : Binding sh t → Option Type
  | .tagged Tag .. | .enum Tag => some Tag
  | .record _ | .union _ => none

/-- Match the optional type before looking up the child. The match exposes the
concrete type to instance search even behind a binding projection. -/
class TagInfo (tag : Option Type) where
  child : HasPointerInfo (tag.getD Unit)

instance {U : Type} [e : Child U] : TagInfo (no_index (some U)) := ⟨e.evidence⟩
instance (priority := low) (x : Option Type) : TagInfo x := ⟨⟨.unknown⟩⟩

/-- Use the declared tag type, even when its tree is identical to an integer's. -/
def policyOf (b : Binding sh t) (_r : b.Providers p) [tag : TagInfo (tagType? b)] : Policy :=
  match b with
  | .record _ | .union _ => .payloads
  | .tagged .. => .tagged tag.child.info
  | .enum _ => .tagOnly tag.child.info

def treePolicy : (b : Binding sh t) → b.Providers p → Policy
  | .record _, _ | .union _, _ => .payloads
  | .tagged .., r => .tagged (ofTree Leaves.info r.1.tree)
  | .enum _, r => .tagOnly (ofTree Leaves.info r.tree)

def providerInfo : (b : Binding sh t) → b.Providers p →
    (v : sh.variants.Index) → (sh.fields v).Index → Info
  | .record _, r, _, i => ofTree Leaves.info (r i).tree
  | .union _, r, v, i => ofTree Leaves.info (r.fields v i).tree
  | .tagged .., r, v, i => ofTree Leaves.info (r.2.fields v i).tree
  | .enum _, _, _, i => Fin.elim0 i

/-- Only an independently laid-out alternative has a provider of its own. -/
def armProvider : (b : Binding sh t) → b.Providers p →
    (v : sh.variants.Index) → Option (Provider (sh.variants.type v) ι p)
  | .record _, _, _ | .enum _, _, _ => none
  | .union _, r, v => r.variant v
  | .tagged .., r, v => r.2.variant v

variable (T : Type) [HasShape T]

variable [arms : ArmInfo T] [c : Children T] [o : Overrides T] [HasPointerInfo T]

/-- Finite checks on the particular providers used by CTypeLike. This
can certify partial metadata too. It does not imply pointer freedom. -/
abbrev Agrees (b : Binding (shapeOf T) t) (r : b.Providers p) [TagInfo (tagType? b)] : Prop :=
  c.policy = treePolicy b r ∧ pointerInfo T = stored T ∧ pointerInfo T = ofTree Leaves.info t ∧
  c.policy = policyOf b r ∧ ∀ j : Fin (shapeOf T).variants.count,
    let v := (shapeOf T).variants.fromFin j
    let arm := (armProvider b r v).map fun ref => ofTree Leaves.info ref.tree
    arm = nominal? T v ∧
    (arm = none ∨ (arms.child v).info.nested = (fields T v).summary) ∧
    ∀ k : Fin ((shapeOf T).fields v).count,
      let i := ((shapeOf T).fields v).fromFin k
      o.info v i = providerInfo b r v i

theorem Agrees.field {b : Binding (shapeOf T) t} {r : b.Providers p} [TagInfo (tagType? b)]
    (h : Agrees T b r)
    (v : (shapeOf T).variants.Index) (i : ((shapeOf T).fields v).Index) :
    o.info v i = providerInfo b r v i := by
  have hv := h.2.2.2.2 ((shapeOf T).variants.toFin v)
  dsimp only at hv; rw [Slots.from_to] at hv
  simpa only [Slots.from_to] using hv.2.2 (((shapeOf T).fields v).toFin i)

section Default

variable (ι : Type) [Leaves ι] [HasLayout T] [HasLayoutTree T ι] [HasBinding T ι]
  [a : CTypeLike T ι] [TagInfo (tagType? (bindingOf T))]

abbrev Full := Check (Agrees T (bindingOf T) a.providers)

theorem Full.agrees [h : Full T ι] : Agrees T (bindingOf T) a.providers := Check.proof h

theorem Full.ofAgrees (h : Agrees T (bindingOf T) a.providers) : Full T ι := Check.ofProof h

end Default

section Explicit

variable {A : Type} (abi : A) (X ι : Type) [HasShape X] [HasLayoutIn abi X]
  [HasLayoutTreeIn abi X ι] [HasBindingIn abi X ι] [a : CTypeLikeIn abi X ι]
  [Leaves ι] [TagInfo (tagType? (bindingIn abi X))] [ArmInfo X] [Children X] [Overrides X] [HasPointerInfo X]

abbrev FullIn := Check (Agrees X (bindingIn abi X) a.providers)

theorem FullIn.agrees [h : FullIn abi X ι] : Agrees X (bindingIn abi X) a.providers :=
  Check.proof h

theorem FullIn.ofAgrees (h : Agrees X (bindingIn abi X) a.providers) : FullIn abi X ι :=
  Check.ofProof h

end Explicit
end Silmaril.PointerMeta
