module

public import Silmaril.Formats.Category.Parser.Defs
public import Silmaril.Formats.Category.Parser.Monoidal.Thms
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Silmaril.Proofs.Formats.Category.Parser.Basic
import Silmaril.Proofs.Formats.Category.Parser.Limits
import Silmaril.Proofs.Formats.Category.Parser.Coproducts

@[expose] public section

namespace Silmaril.Formats
open CategoryTheory CategoryTheory.Limits

namespace RelParser

instance : ofEncCat₂.Faithful where
  map_injective {X Y} := by
    intro f g h
    exact EncCat₂.hom_ext (funext fun x => Option.some.inj
      (congrArg (fun k : ofEncCat₂.obj X ⟶ ofEncCat₂.obj Y => k.transport x) h)) (congrArg Hom.project h)

instance : ofByteRelation.Faithful := inferInstanceAs ((EncCat.incl Bytes ⋙ ofEncCat₂).Faithful)

theorem ofEncCat₂_obj_bijective : Function.Bijective ofEncCat₂.obj :=
  Proofs.Formats.Category.Parser.ofEncCat₂_obj_bijective

/-- A live singleton forces a terminal candidate to have an input. A dead singleton can
then choose either `none` or that input as its transport. -/
theorem no_terminal (T : RelParser) : IsEmpty (IsTerminal T) :=
  Proofs.Formats.Category.Parser.no_terminal T

end RelParser

namespace FunRelParser

instance : ofFunEncCat₂.Faithful where
  map_injective h := InducedCategory.hom_ext
    (RelParser.ofEncCat₂.map_injective (congrArg (fun k => k.hom) h))

instance (σ : Type) : (ofFunEncCat σ).Faithful where
  map_injective h := InducedCategory.hom_ext (EncCat.hom_ext (congrArg (fun k => k.hom.project) h))

instance : ofByteUnambiguous.Faithful := inferInstanceAs ((ofFunEncCat Bytes).Faithful)

end FunRelParser

namespace DecoderParser

/-- The relational square and the executable square assert exactly the same success law. -/
theorem preserves_iff {X Y : DecoderParser} (transport : X.Input → Option Y.Input)
    (project : X.Output → Y.Output) :
    (∀ {x y}, X.parse x = some y → ∃ x', transport x = some x' ∧ Y.parse x' = some (project y)) ↔
      (∀ {x y}, X.parse x = some y → (transport x).bind Y.parse = some (project y)) :=
  ⟨fun h _ _ hx => Option.bind_eq_some_iff.mpr (h hx),
    fun h _ _ hx => Option.bind_eq_some_iff.mp (h hx)⟩

def toFunRelFullyFaithful : toFunRel.FullyFaithful where
  preimage := Hom.ofGraph
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : toFunRel.Full := toFunRelFullyFaithful.full
instance : toFunRel.Faithful := toFunRelFullyFaithful.faithful

end DecoderParser

namespace Graded

variable {R : Type} [Preorder R] {C D : Type 1} [Category C] [Category D]

/-- Grading retains a hom-set bijection and adds only the grade comparison. -/
def mapBaseFullyFaithful {F : C ⥤ D} (h : F.FullyFaithful) :
    (mapBase (R := R) F).FullyFaithful where
  preimage f := ⟨h.preimage f.hom, f.grade_le⟩
  map_preimage f := Hom.ext (h.map_preimage f.hom)
  preimage_map f := Hom.ext (h.preimage_map f.hom)

end Graded
end Silmaril.Formats
end

public section

namespace Silmaril
open CategoryTheory CategoryTheory.Limits

variable {σ : Type}

/-- Fixed-carrier encodings have terminal objects, binary products and equalizers.
A cone's syntax consists of coherent output families sharing one input. -/
instance EncCat.finiteLimits : HasFiniteLimits (EncCat σ) :=
  Proofs.Formats.Category.Parser.relationFiniteLimits σ

/-- The same coherent families are functional when every component is functional. -/
instance FunEncCat.finiteLimits : HasFiniteLimits (FunEncCat σ) :=
  Proofs.Formats.Category.Parser.functionalFiniteLimits σ

instance Formats.byteUnambiguousFiniteLimits : HasFiniteLimits Formats.ByteUnambiguousRelationCat :=
  FunEncCat.finiteLimits (σ := Formats.Bytes)

instance FunEncCat.inclusionPreservesFiniteLimits : PreservesFiniteLimits (FunEncCat.ι σ) :=
  Proofs.Formats.Category.Parser.inclusionPreservesFiniteLimits σ

/-- The tagged union is the binary coproduct in the relational fiber. -/
def EncCat.taggedCofanIsColimit (X Y : EncCat σ) :
    IsColimit (BinaryCofan.mk (X.taggedInl Y) (X.taggedInr Y)) :=
  Proofs.Formats.Category.Parser.taggedCofanIsColimit X Y

instance EncCat.binaryCoproducts : HasBinaryCoproducts (EncCat σ) :=
  Proofs.Formats.Category.Parser.relationBinaryCoproducts σ

/-- The same tagged union is functional exactly when no input is accepted by both branches. -/
theorem FunEncCat.taggedUnion_functional_iff (X Y : FunEncCat σ) :
    (X.obj.taggedUnion Y.obj).rel.Functional ↔ Disjoint X.obj.rel.domain Y.obj.rel.domain :=
  Proofs.Formats.Category.Parser.taggedUnion_functional_iff X Y

@[expose] def FunEncCat.disjointUnion (X Y : FunEncCat σ)
    (h : Disjoint X.obj.rel.domain Y.obj.rel.domain) : FunEncCat σ :=
  ⟨X.obj.taggedUnion Y.obj, (taggedUnion_functional_iff X Y).mpr h⟩

/-- For disjoint domains the tagged union also has the coproduct universal property in the
functional fiber. -/
def FunEncCat.disjointCofanIsColimit (X Y : FunEncCat σ)
    (h : Disjoint X.obj.rel.domain Y.obj.rel.domain) :
    IsColimit (BinaryCofan.mk (X := X) (Y := Y) (P := disjointUnion X Y h)
      ⟨X.obj.taggedInl Y.obj⟩ ⟨X.obj.taggedInr Y.obj⟩) :=
  Proofs.Formats.Category.Parser.functionalTaggedCofanIsColimit X Y h

end Silmaril
