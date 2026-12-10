module

public import Silmaril.Machine.ArchFragment.Category.Defs

/-!
# Laws of the fixed-schema architecture category

The conversions preserve the original architecture data. The whole-state functor is
faithful because it keeps both data fields of a structural arrow. For a failure of
fullness on RV64, see `Category/Examples.lean`.
-/

@[expose] public section

namespace Silmaril.Machine.ArchFragment

open CategoryTheory RegisterFragment RegisterLayout

variable {S : Schema} {M : Type → Type}

@[simp] theorem Arch.over_toArch (A : Arch M) : A.over.toArch = A := rfl

namespace ArchOver

@[simp] theorem toArch_over (A : ArchOver S M) : A.toArch.over = A := rfl

variable [Functor M] [LawfulFunctor M] {A B C : ArchOver S M}

/-- Equality of arrows requires only equality of instruction maps and state frames. -/
@[ext] theorem hom_ext {f g : A ⟶ B} (hr : f.reindex = g.reindex)
    (hf : f.frame = g.frame) : f = g := Hom.ext hr hf

@[simp] theorem id_reindex (A : ArchOver S M) (j : A.Inst) : Hom.reindex (𝟙 A) j = j := rfl
@[simp] theorem id_frame (A : ArchOver S M) : Hom.frame (𝟙 A) = RegisterFrame.id A.State := rfl
@[simp] theorem comp_reindex (f : A ⟶ B) (g : B ⟶ C) (k : C.Inst) :
    Hom.reindex (f ≫ g) k = f.reindex (g.reindex k) := rfl
@[simp] theorem comp_frame (f : A ⟶ B) (g : B ⟶ C) :
    Hom.frame (f ≫ g) = g.frame.comp f.frame := rfl

instance toFrag_faithful : (toFrag (S := S) (M := M)).Faithful where
  map_injective h := hom_ext (congrArg Frag.Hom.reindex h) (congrArg Frag.Hom.frame h)

/-- The square in `Frag M` with the original schema arrows as its vertical sides. -/
theorem schemaHom_naturality (f : A ⟶ B) :
    LayoutFrag.toFrag.map (toLayoutFrag.map f) ≫ B.toArch.schemaHom =
      A.toArch.schemaHom ≫ toFrag.map f :=
  schemaHom.naturality f

end ArchOver

end Silmaril.Machine.ArchFragment
