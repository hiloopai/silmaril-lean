module

public import Silmaril.Machine.MemInterface.FenceKind.Defs

/-!
# Initial object in the fence-kind category

`PEmpty` is the initial object of `FenceKindCat`: for any fence-kind type `K`
there is a unique renaming `PEmpty ⟶ K`, given by `PEmpty.elim`.

The uniqueness proof uses the fact that any two functions out of `PEmpty` are
equal (since there are no elements to distinguish them).
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.FenceKind.FenceKindCat

open CategoryTheory

/-- The unique renaming out of `PEmpty` into any fence-kind type. -/
def initialHom (K : FenceKindCat) : (⟨PEmpty⟩ : FenceKindCat) ⟶ K :=
  ⟨PEmpty.elim, fun a => a.elim⟩

/-- `PEmpty` is the initial fence-kind type: there is at most one renaming
from it to any other type. -/
theorem initialHom_unique (K : FenceKindCat) (f : (⟨PEmpty⟩ : FenceKindCat) ⟶ K) :
    f = initialHom K :=
  Hom.ext (funext fun a => a.elim)

/-- `PEmpty ⟶ K` is a singleton. -/
instance instUniquePEmptyHom (K : FenceKindCat) : Unique ((⟨PEmpty⟩ : FenceKindCat) ⟶ K) where
  default := initialHom K
  uniq f  := initialHom_unique K f

end Silmaril.Machine.MemInterface.FenceKind.FenceKindCat
