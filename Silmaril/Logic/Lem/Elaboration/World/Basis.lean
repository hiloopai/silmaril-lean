module

public import Silmaril.Logic.Lem.Pattern.Defs
public import Silmaril.Logic.Lem.Core.Library.Symbols
public import Silmaril.Logic.Lem.Elaboration.World.Observation

/-! # Initial unnamed primitives on designated type carriers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

/-- The reference is fixed by the policy before elaboration. Symbols here
have no source keys. An expression or declaration rule must authorize use. -/
structure Basis (D : TypeModel) where
  frag : Fragment
  symbolEq : frag.SymbolEq := .unknown
  reference : @Model D frag
  implementation : @Model D frag := reference
  observe : Observe implementation := .unknown
  correct : implementation = reference := by rfl
  abstractModel : [TypeModel] → Model frag := fun [_] s _ δ => (s.body.denote δ).point

variable {D : TypeModel} {F G H : Fragment}

def Basis.empty (D : TypeModel) : Basis D where
  frag := ⟨fun _ => Empty⟩
  reference _ c := nomatch c

def Basis.sum (a b : Basis D) : Basis D where
  frag := a.frag.sum b.frag
  symbolEq := a.symbolEq.sum b.symbolEq
  reference := @Model.sum D _ _ a.reference b.reference
  implementation := @Model.sum D _ _ a.implementation b.implementation
  observe := a.observe.sum b.observe
  correct := by rw [a.correct, b.correct]
  abstractModel := fun [_] => a.abstractModel.sum b.abstractModel

def Basis.left (a b : Basis D) : @Pattern.Includes D _ _ (a.sum b).reference a.reference :=
  ⟨Hom.left, rfl⟩

def Basis.right (a b : Basis D) : @Pattern.Includes D _ _ (a.sum b).reference b.reference :=
  ⟨Hom.right, rfl⟩

/-- Lift a fixed interpretation to a family. A symbol can only be
constructed on the intended carriers. No type-model equality test is needed. -/
def Basis.on (M : @Model D F) (T : TypeModel) : Basis T where
  frag := ⟨fun s => {c : F.Const s // D = T}⟩
  reference s c := (c.property ▸ M : @Model T F) s c.val

/-- Carry a comparator through the carrier restriction. Only the
underlying symbols are compared. The two carrier proofs are irrelevant. -/
def Basis.onWith (M : @Model D F) (cmp : F.SymbolEq) (T : TypeModel) : Basis T :=
  {Basis.on M T with symbolEq := fun s x y =>
    (cmp s x.val y.val).map fun e => ⟨Subtype.ext e.down⟩}

/-- Transport an observation along the same proof as the value. -/
def Basis.observed (M : @Model D F) (obs : Observe M) (T : TypeModel) : Basis T :=
  {Basis.on M T with observe := fun s ⟨c, h⟩ =>
    Observation.transport h (by cases h; rfl) (obs s c)}

def Basis.onSelf (M : @Model D F) : @Pattern.Includes D _ _ (Basis.on M D).reference M :=
  ⟨fun _ c => ⟨c, rfl⟩, rfl⟩

/-- Compose an inclusion into the runtime with an inclusion of a component. -/
def includeThrough {M : @Model D F} {N : @Model D G} {L : @Model D H}
    (outer : @Pattern.Includes D _ _ M N) (inner : @Pattern.Includes D _ _ N L) :
    @Pattern.Includes D _ _ M L :=
  ⟨inner.hom.comp outer.hom, (congrArg (@Model.reduct D _ _ inner.hom) outer.agrees).trans inner.agrees⟩

end Silmaril.Logic.Lem.Elaboration
