module

public import Silmaril.Prelude.ValueFamily.Defs
public import Silmaril.Prelude.LayoutTree.Defs

/-! # Selected field layouts and optional typed trees -/

@[expose] public section
namespace Silmaril.ValueFamily

variable {Fam : Type _} {A : Type} (abi : A) (F : Fam) [Family.{_,0,0} F]

/-- Each dictionary describes the type at this tag under this ABI. -/
class FieldLayouts where
  atTag : (t : Tag F) → HasLayoutIn abi (El F t)

instance (priority := low) [h : ∀ t, HasLayoutIn abi (El F t)] : FieldLayouts abi F := ⟨h⟩

/-- Each tree must agree with the selected layout dictionary at the same tag. -/
class FieldTrees (ι : outParam Type) [l : FieldLayouts abi F] where
  atTag : (t : Tag F) → @HasLayoutTreeIn _ abi (El F t) ι (l.atTag t)

instance (priority := low) {ι : Type} [l : FieldLayouts abi F]
    [h : ∀ t, @HasLayoutTreeIn _ abi (El F t) ι (l.atTag t)] : FieldTrees abi F ι := ⟨h⟩

end Silmaril.ValueFamily
