module

public import Silmaril.Logic.Lem.Elaboration.World.Defs
public import Silmaril.Logic.Lem.ToHOL.Thms
public import Silmaril.Logic.Institution.Admission.Thms
public import Silmaril.Logic.Institution.Theory

/-! # Defined Lem environments

A world carries resolved identities. Its presentation contains checked HOL
equations in the induced family. Import contracts can additionally restrict
primitive interpretations, including their nominal carriers. Assertions are
universally closed Core terms. Source claims are never added to the theory
by virtue of their names. -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development

open Core CategoryTheory
open Institution (Presentation)
open Institution.Admission (Predicate)
open Elaboration (World Entry)

variable {F G : Fragment}

structure Contract (F : Fragment) where
  imports : Predicate (Interpretation F)
  laws : Set (Lem.ToHOL.family.Assertion F)

def Contract.admitted (C : Contract F) : Predicate (Interpretation F) :=
  C.imports ∩ (Lem.ToHOL.family.plain.room F).modelsOf C.laws

/-- Carry forward old obligations and impose the new ones. -/
def Contract.extend (C : Contract F) (f : Core.Hom F G) (A : Contract G) : Contract G :=
  ⟨Interpretation.reduct f ⁻¹' C.imports ∩ A.imports, Lem.ToHOL.family.map f '' C.laws ∪ A.laws⟩

/-- Keep source names and implementation data in the signature. -/
structure Signature where
  world : World
  contract : Contract world.frag

abbrev Signature.frag (S : Signature) := S.world.frag

def Signature.presentation (S : Signature) : Presentation Lem.ToHOL.institution.I :=
  ⟨S.frag, S.contract.laws⟩

abbrev Signature.Model (S : Signature) := ↥S.contract.admitted

/-- An injective declaration map preserving old names, primitive identities,
presented laws and the interpretation contract on imports. -/
structure Embedding (S T : Signature) where
  hom : Core.Hom S.frag T.frag
  injective : ∀ s, Function.Injective (hom s)
  names : ∀ k c, S.world.lookup k = some c → T.world.lookup k = some (c.map hom)
  families : ∀ k a, S.world.familyAt k = some a → T.world.familyAt k = some (a.map hom)
  data : S.world.data.comp hom = T.world.data
  lists : S.world.lists.comp hom = T.world.lists
  laws : Set.MapsTo (Lem.ToHOL.family.map hom) S.contract.laws T.contract.laws
  imports : Set.MapsTo (Interpretation.reduct hom) T.contract.imports S.contract.imports

namespace Embedding

variable {S T U : Signature}

theorem ext {f g : Embedding S T} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

def presentation (f : Embedding S T) : S.presentation ⟶ T.presentation :=
  ⟨f.hom, f.laws⟩

def id (S : Signature) : Embedding S S where
  hom := .id _
  injective _ := Function.injective_id
  names _ _ h := h
  families _ _ h := h
  data := rfl
  lists := rfl
  laws := Presentation.mapsTo_id S.presentation
  imports _ h := h

def comp (f : Embedding S T) (g : Embedding T U) : Embedding S U where
  hom := f.hom.comp g.hom
  injective s := (g.injective s).comp (f.injective s)
  names k c h := g.names k _ (f.names k c h)
  families k a h := g.families k _ (f.families k a h)
  data := (congrArg (Core.Hom.comp · g.hom) f.data).trans g.data
  lists := (congrArg (Core.Hom.comp · g.hom) f.lists).trans g.lists
  laws := Presentation.Hom.mapsTo_comp f.presentation g.presentation
  imports _ h := f.imports (g.imports h)

def reduct (f : Embedding S T) (N : T.Model) : S.Model :=
  ⟨N.val.reduct f.hom, f.imports N.property.1, fun p hp =>
    (Lem.ToHOL.family.plain.sat_map f.hom N.val p).mp (N.property.2 _ (f.laws hp))⟩

end Embedding

instance : Category Signature where
  Hom := Embedding
  id := Embedding.id
  comp := Embedding.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Forget the names and imports, retaining the equational presentation. -/
def presentations : Signature ⥤ Presentation Lem.ToHOL.institution.I where
  obj := Signature.presentation
  map := Embedding.presentation
  map_id _ := rfl
  map_comp _ _ := rfl

instance : presentations.Faithful :=
  ⟨fun h => Embedding.ext (congrArg Presentation.Hom.sig h)⟩

def plain : Silmaril.Inst.Plain Signature where
  Sen S := Sentence S.frag
  map f := Sentence.map f.hom
  map_id S := Core.plain.map_id S.frag
  map_comp f g := Core.plain.map_comp f.hom g.hom
  Mod := Signature.Model
  reduct := Embedding.reduct
  reduct_id _ _ := rfl
  reduct_comp _ _ _ := rfl
  Sat M p := p.holds M.val
  sat_map f M p := p.holds_map f.hom M.val

abbrev institution := plain.toInst

/-- Forgetting admission on models preserves the meaning of each assertion. -/
def restrict (S : Signature) : Institution.Corridor (Core.plain.room S.frag) (plain.room S) :=
  ⟨id, Silmaril.Inst.Disc.functor Subtype.val, fun _ _ => Iff.rfl⟩

end Silmaril.Logic.Lem.Development
