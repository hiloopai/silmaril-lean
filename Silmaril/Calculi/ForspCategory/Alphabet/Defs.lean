module

public import Silmaril.Calculi.ForspCategory.Category.Thms
public import Silmaril.Calculi.ForspMaps.Thms
import Silmaril.Proofs.Calculi.ForspCategory.Renaming

/-! # Forsp signatures and change of alphabet -/

@[expose] public section
namespace Silmaril.Calculi.ForspCategory

open CategoryTheory Forsp

/-- A code signature fixes the alphabets and its single reserved symbol. -/
structure Signature where
  S : Type
  D : Type
  P : Type
  quote : S

abbrev Signature.Code (A : Signature) := Program A.quote A.D A.P
abbrev Signature.programs (A : Signature) := Programs A.quote A.D A.P

/-- Syntax has no world. Symbol equality and quote are preserved and
reflected. Data and primitive indices may be identified. -/
structure Renaming (A B : Signature) where
  map : Map A.S A.D A.P Unit B.S B.D B.P Unit
  injective : Function.Injective map.sym
  quote : map.sym A.quote = B.quote

instance : Category Signature where
  Hom := Renaming
  id _ := ⟨Map.id, fun _ _ h => h, rfl⟩
  comp f g := ⟨g.map.comp f.map, g.injective.comp f.injective,
    (congrArg g.map.sym f.quote).trans g.quote⟩

theorem Balanced.map {S D P W S' D' P' W' : Type} {q : S} {q' : S'}
    (m : Map S D P W S' D' P' W') (hi : Function.Injective m.sym) (hq : m.sym q = q')
    {xs : List (Obj S D P)} (hx : Balanced q xs) : Balanced q' (xs.map m.obj) :=
  Proofs.balanced_map m hi hq hx

variable {A B C : Signature}

/-- Uses the core map on entire objects, including labels and captured environments. -/
def rename (σ : A ⟶ B) (p : A.Code) : B.Code :=
  ⟨p.val.map σ.map.obj, Balanced.map σ.map σ.injective σ.quote p.property⟩

@[simp] theorem rename_skip (σ : A ⟶ B) : rename σ .skip = .skip := rfl

theorem rename_seq (σ : A ⟶ B) (p q : A.Code) :
    rename σ (p.seq q) = (rename σ p).seq (rename σ q) :=
  Subtype.ext List.map_append

/-- Change of alphabet is a functor on actual programs. -/
def renamingFunctor (σ : A ⟶ B) : A.programs ⥤ B.programs :=
  Programs.interpret .store (fun p => (rename σ p).arrow) rfl (rename_seq σ)

end Silmaril.Calculi.ForspCategory
