module

public import Silmaril.SSA.MLIR.Institution.Regionless.Thms

/-! The symbols of a dialect whose profiles have no isolated regions. -/

@[expose] public section

namespace Silmaril.MLIRSSA

open MLIR.Institution CategoryTheory

/-- Retain the original sorts and the original symbols at every empty-region profile. -/
def core : Signature true ⥤ Signature false where
  obj S := ⟨S.Ty, fun p => S.Op p.withRegions⟩
  map f := ⟨f.sort, fun o => f.symbol o⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion remembers the symbol itself, including any operation attributes. -/
def inclusion : core ⋙ Signature.withRegions ⟶ 𝟭 _ where
  app S := ⟨id, fun | .lift o => o⟩
  naturality S T f := by
    apply congrArg (Signature.Hom.mk (S := Signature.withRegions.obj (core.obj S)) (T := T) f.sort)
    funext a p o
    cases o; rfl

variable {S : Signature true}

def restrict (M : Model S) : Model (core.obj S) :=
  (M.reduct (inclusion.app S)).restrictRegionless

def embed (e : Equation (core.obj S)) : Equation S :=
  e.withRegions.map (inclusion.app S)

theorem holds_embed (M : Model S) (e : Equation (core.obj S)) :
    (embed e).Holds M ↔ e.Holds (restrict M) :=
  (satisfaction (inclusion.app S) M e.withRegions).trans (satisfaction_withRegions _ e)

end Silmaril.MLIRSSA
