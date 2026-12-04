module

public import Silmaril.Formats.Category.Defs
public import Silmaril.Encoding.FunctionalCat

/-! Parser squares with partial input transport and total output projection. -/

@[expose] public section

namespace Silmaril.Formats
open CategoryTheory

/-- A parser specified by a relation between input and output. -/
structure RelParser where
  Input : Type
  Output : Type
  rel : EncRel Input Output

namespace RelParser

/-- A transport may fail outside the source relation's domain. -/
@[ext] structure Hom (X Y : RelParser) where
  transport : X.Input → Option Y.Input
  project : X.Output → Y.Output
  preserves : ∀ {x y}, X.rel x y → ∃ x', transport x = some x' ∧ Y.rel x' (project y)

instance : Category RelParser where
  Hom := Hom
  id _ := ⟨some, id, fun h => ⟨_, rfl, h⟩⟩
  comp f g := ⟨fun x => (f.transport x).bind g.transport, g.project ∘ f.project, by
    intro x y h
    obtain ⟨x', hx', hy⟩ := f.preserves h
    obtain ⟨x'', hx'', hz⟩ := g.preserves hy
    exact ⟨x'', hx' ▸ hx'', hz⟩⟩
  id_comp _ := Hom.ext rfl rfl
  comp_id f := Hom.ext (funext fun x => Option.bind_fun_some (f.transport x)) rfl
  assoc f g h := Hom.ext (funext fun x => Option.bind_assoc (f.transport x) g.transport h.transport) rfl

/-- Total transports include as always-successful partial transports. -/
def ofEncCat₂ : EncCat₂ ⥤ RelParser where
  obj X := ⟨X.carrier, X.ast, X.rel⟩
  map f := ⟨some ∘ f.onCarrier, f.fn, fun h => ⟨_, rfl, f.preserves _ _ h⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Fixed-byte squares act by identity on the input. -/
def ofByteRelation : ByteRelationCat ⥤ RelParser := EncCat.incl Bytes ⋙ ofEncCat₂

def IsFunctional : ObjectProperty RelParser := fun X => X.rel.Functional

end RelParser

/-- The full subcategory on parsers with at most one output per input. -/
abbrev FunRelParser := RelParser.IsFunctional.FullSubcategory

namespace FunRelParser

abbrev forget : FunRelParser ⥤ RelParser := RelParser.IsFunctional.ι

def ofFunEncCat₂ : FunEncCat₂ ⥤ FunRelParser :=
  RelParser.IsFunctional.lift (FunEncCat₂.ι ⋙ RelParser.ofEncCat₂) fun X => X.property

def ofFunEncCat (Input : Type) : FunEncCat Input ⥤ FunRelParser :=
  FunEncCat₂.inclFun Input ⋙ ofFunEncCat₂

def ofByteUnambiguous : ByteUnambiguousRelationCat ⥤ FunRelParser :=
  ofFunEncCat Bytes

end FunRelParser

end Silmaril.Formats

namespace Silmaril.FunEncCat
open CategoryTheory

variable {σ : Type}

/-- Observe a parsed value through a total projection, on the original parse domain. -/
def view (X : FunEncCat σ) {A : Type} (project : X.obj.ast → A) : FunEncCat σ :=
  ⟨⟨A, X.obj.rel.map project⟩, by
    rintro s _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact congrArg project (X.property hx hy)⟩

def toView (X : FunEncCat σ) {A : Type} (project : X.obj.ast → A) : X ⟶ X.view project :=
  ⟨⟨project, fun _ x hx => ⟨x, hx, rfl⟩⟩⟩

end Silmaril.FunEncCat

namespace Silmaril.Formats
open CategoryTheory

/-- A parser presented by a partial function. -/
structure DecoderParser where
  Input : Type
  Output : Type
  parse : Input → Option Output

namespace DecoderParser

/-- A success-preserving square for executable parsers. -/
@[ext] structure Hom (X Y : DecoderParser) where
  transport : X.Input → Option Y.Input
  project : X.Output → Y.Output
  preserves : ∀ {x y}, X.parse x = some y → (transport x).bind Y.parse = some (project y)

def graph (X : DecoderParser) : FunRelParser :=
  ⟨⟨X.Input, X.Output, EncRel.ofDecoder X.parse⟩, EncRel.ofDecoder_functional X.parse⟩

def Hom.toGraph {X Y : DecoderParser} (f : Hom X Y) : graph X ⟶ graph Y :=
  ⟨⟨f.transport, f.project, fun h => Option.bind_eq_some_iff.mp (f.preserves h)⟩⟩

def Hom.ofGraph {X Y : DecoderParser} (f : graph X ⟶ graph Y) : Hom X Y :=
  ⟨f.hom.transport, f.hom.project, fun h => Option.bind_eq_some_iff.mpr (f.hom.preserves h)⟩

instance : Category DecoderParser where
  Hom := Hom
  id X := Hom.ofGraph (𝟙 (graph X))
  comp f g := Hom.ofGraph (f.toGraph ≫ g.toGraph)
  id_comp _ := Hom.ext rfl rfl
  comp_id f := Hom.ext (funext fun x => Option.bind_fun_some (f.transport x)) rfl
  assoc f g h := Hom.ext (funext fun x => Option.bind_assoc (f.transport x) g.transport h.transport) rfl

/-- Enrich a successful parse with its input, retaining the same success domain. -/
def retainInput (X : DecoderParser) : DecoderParser :=
  ⟨X.Input, X.Input × X.Output, fun x => (X.parse x).map (x, ·)⟩

/-- Forget the retained input while keeping the parser square on the original carrier. -/
def toParsed (X : DecoderParser) : X.retainInput ⟶ X :=
  ⟨some, Prod.snd, by
    intro x a h
    obtain ⟨out, hout, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hout⟩

/-- Present an executable parser by its graph, retaining the whole square. -/
def toFunRel : DecoderParser ⥤ FunRelParser where
  obj := graph
  map := Hom.toGraph
  map_id _ := rfl
  map_comp _ _ := rfl

end DecoderParser

/-- Attach a grade independently of the parse contract. Arrows can lower the grade. -/
structure Graded (R : Type) (C : Type 1) where
  base : C
  grade : R

namespace Graded

variable {R : Type} [Preorder R] {C D : Type 1} [Category C] [Category D]

@[ext] structure Hom (X Y : Graded R C) where
  hom : X.base ⟶ Y.base
  grade_le : Y.grade ≤ X.grade

instance : Category (Graded R C) where
  Hom := Hom
  id X := ⟨𝟙 X.base, le_rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, g.grade_le.trans f.grade_le⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

def gradeFunctor : Graded R C ⥤ Rᵒᵈ where
  obj X := OrderDual.toDual X.grade
  map f := homOfLE f.grade_le
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def forgetGrade : Graded R C ⥤ C where
  obj X := X.base
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Apply a functor to the parser while retaining its grade. -/
def mapBase (F : C ⥤ D) : Graded R C ⥤ Graded R D where
  obj X := ⟨F.obj X.base, X.grade⟩
  map f := ⟨F.map f.hom, f.grade_le⟩
  map_id X := Hom.ext (F.map_id X.base)
  map_comp f g := Hom.ext (F.map_comp f.hom g.hom)

end Graded
end Silmaril.Formats

namespace Silmaril.EncCat
open CategoryTheory

variable {σ : Type}

/-- Tagged grammar union with the carrier held fixed. -/
def taggedUnion (X Y : EncCat σ) : EncCat σ :=
  ⟨X.ast ⊕ Y.ast, fun s => Sum.elim (X.rel s) (Y.rel s)⟩

def taggedInl (X Y : EncCat σ) : X ⟶ taggedUnion X Y := ⟨Sum.inl, fun _ _ h => h⟩

def taggedInr (X Y : EncCat σ) : Y ⟶ taggedUnion X Y := ⟨Sum.inr, fun _ _ h => h⟩

end Silmaril.EncCat
