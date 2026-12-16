module

public import Silmaril.Prelude.ValueFamily.CStruct.Layout
public import Silmaril.Prelude.ValueFamily.Algebra.Defs

/-! # Concatenated C field families -/

@[expose] public section
namespace Silmaril.ValueFamily

variable {Fam Fam' : Type _} {A ι : Type} (abi : A) (F : Fam) (G : Fam')
  [Family.{_,0,0} F] [Family.{_,0,0} G]

/-- A family with no tags can contribute no leaves, even inside a nested pair. -/
class EmptyTags (F : Fam) [Family.{_,0,0} F] : Prop where
  absurd : Tag F → False

instance : EmptyTags Nil := ⟨fun t => nomatch t⟩
instance [EmptyTags F] [EmptyTags G] : EmptyTags (Pair F G) :=
  ⟨Sum.elim (EmptyTags.absurd (F := F)) (EmptyTags.absurd (F := G))⟩

/-- Select any vocabulary explicitly when there are no leaves to determine it. -/
abbrev FieldTrees.empty (ι : Type) [FieldLayouts abi F] [EmptyTags F] : FieldTrees abi F ι :=
  ⟨fun t => (EmptyTags.absurd (F := F) t).elim⟩

instance : FieldLayouts abi Nil := ⟨fun t => nomatch t⟩
instance (priority := low) : FieldTrees abi Nil ScalarABI.CScalar := .empty abi Nil _

instance [f : FieldLayouts abi F] [g : FieldLayouts abi G] : FieldLayouts abi (Pair F G) where
  atTag
    | .inl t => f.atTag t
    | .inr t => g.atTag t

/-- A selected pair provider takes precedence over either form of composition. -/
instance (priority := default - 2) FieldTrees.pair [FieldLayouts abi F] [FieldLayouts abi G]
    [f : FieldTrees abi F ι] [g : FieldTrees abi G ι] : FieldTrees abi (Pair F G) ι where
  atTag
    | .inl t => f.atTag t
    | .inr t => g.atTag t

/-- Consult the nonempty side before the general pair instance can select a scalar fallback. -/
instance (priority := default - 1) [FieldLayouts abi F] [FieldLayouts abi G]
    [EmptyTags F] [g : FieldTrees abi G ι] : FieldTrees abi (Pair F G) ι :=
  FieldTrees.pair abi F G (f := .empty abi F ι) (g := g)

instance (priority := default - 1) [FieldLayouts abi F] [FieldLayouts abi G]
    [EmptyTags G] [f : FieldTrees abi F ι] : FieldTrees abi (Pair F G) ι :=
  FieldTrees.pair abi F G (f := f) (g := .empty abi G ι)

namespace CStruct

/-- Flatten or split the *values*. Each of the three records has its own packing policy. -/
@[instance_reducible] def pairIso (packed left right : Bool := false) :
    LayoutIso (CStruct abi F left × CStruct abi G right) (CStruct abi (Pair F G) packed) where
  toFun x := ⟨Pair.join (x.1.get, x.2.get)⟩
  invFun y := (⟨(Pair.split y.get).1⟩, ⟨(Pair.split y.get).2⟩)
  left_inv _ := rfl
  right_inv y := congrArg mk (Pair.join_split y.get)

instance {packed left right : Bool} :
    LayoutIso (CStruct abi F left × CStruct abi G right) (CStruct abi (Pair F G) packed) :=
  pairIso abi F G packed left right

end CStruct
end Silmaril.ValueFamily
