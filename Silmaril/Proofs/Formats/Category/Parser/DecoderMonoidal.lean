module

public import Silmaril.Formats.Category.Parser.Monoidal.Decoder.Defs

@[expose] public section

namespace Silmaril.Proofs.Formats.Category.Parser.DecoderMonoidal
open Silmaril.Formats CategoryTheory MonoidalCategory
open DecoderParser

theorem mapPair {X Y U V : DecoderParser} (f : X ⟶ Y) (g : U ⟶ V) :
    toFunRel.map (f ⊗ₘ g) =
      (graphTensorIso X U).inv ≫ (toFunRel.map f ⊗ₘ toFunRel.map g) ≫ (graphTensorIso Y V).hom := by
  apply FunRelParser.toRel.map_injective
  apply RelParser.Hom.ext
  · funext x
    change _ = ((f.transport x.1).bind (fun a => (g.transport x.2).map (a, ·))).bind some
    exact (Option.bind_fun_some _).symm
  · rfl

theorem mapWhiskerLeft (X : DecoderParser) {Y Z : DecoderParser} (f : Y ⟶ Z) :
    toFunRel.map (X ◁ f) =
      (graphTensorIso X Y).inv ≫ (graph X ◁ toFunRel.map f) ≫ (graphTensorIso X Z).hom := by
  apply FunRelParser.toRel.map_injective
  apply RelParser.Hom.ext
  · funext x
    change _ = ((f.transport x.2).map (x.1, ·)).bind some
    exact (Option.bind_fun_some _).symm
  · rfl

theorem mapWhiskerRight {X Y : DecoderParser} (f : X ⟶ Y) (Z : DecoderParser) :
    toFunRel.map (f ▷ Z) =
      (graphTensorIso X Z).inv ≫ (toFunRel.map f ▷ graph Z) ≫ (graphTensorIso Y Z).hom := by
  apply FunRelParser.toRel.map_injective
  apply RelParser.Hom.ext
  · funext x
    change _ = ((f.transport x.1).bind (fun a => some (a, x.2))).bind some
    exact (Option.bind_fun_some _).symm
  · rfl

theorem swapRight (X : DecoderParser) {Y Z : DecoderParser} (f : Y ⟶ Z) :
    (X ◁ f) ≫ (swap X Z).hom = (swap X Y).hom ≫ (f ▷ X) := by
  have e := BraidedCategory.braiding_naturality_right (graph X).obj f.toGraph.hom
  have ht := congrArg RelParser.Hom.transport e
  have hp := congrArg RelParser.Hom.project e
  exact Hom.ext ht hp

theorem swapLeft {X Y : DecoderParser} (f : X ⟶ Y) (Z : DecoderParser) :
    (f ▷ Z) ≫ (swap Y Z).hom = (swap X Z).hom ≫ (Z ◁ f) := by
  have e := BraidedCategory.braiding_naturality_left f.toGraph.hom (graph Z).obj
  have ht := congrArg RelParser.Hom.transport e
  have hp := congrArg RelParser.Hom.project e
  exact Hom.ext ht hp

theorem copyNatural {X Y : DecoderParser} (f : X ⟶ Y) :
    f ≫ copy Y = copy X ≫ (f ⊗ₘ f) := by
  have e := RelParser.copy_natural f.toGraph.hom
  have ht := congrArg RelParser.Hom.transport e
  have hp := congrArg RelParser.Hom.project e
  exact Hom.ext ht hp

theorem discardTotal {X Y : DecoderParser} (f : X ⟶ Y) :
    f ≫ discard Y = discard X ↔ ∀ x, (f.transport x).isSome := by
  let e := RelParser.discard_natural_iff f.toGraph.hom
  constructor
  · intro h
    exact e.mp (RelParser.Hom.ext (congrArg Hom.transport h) (congrArg Hom.project h))
  · intro h
    have eq := e.mpr h
    have ht := congrArg RelParser.Hom.transport eq
    have hp := congrArg RelParser.Hom.project eq
    exact Hom.ext ht hp

end Silmaril.Proofs.Formats.Category.Parser.DecoderMonoidal
