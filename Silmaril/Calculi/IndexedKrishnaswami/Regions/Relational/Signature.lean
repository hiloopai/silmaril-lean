module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Defs

/-! # Profile-preserving maps into Krishnaswami's SSA signature category -/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions.Relational

open CategoryTheory
open Silmaril.MLIRSSA (sig packet)
open Silmaril.SSA.CalculusInstitution (SigMap substTy)

variable {S T : Silmaril.MLIR.Institution.Signature false}

theorem map_packet (f : S ⟶ T) {n : Nat} (Γ : Fin n → S.Ty) :
    substTy (Ty.base ∘ f.sort) (packet Γ) = packet (f.sort ∘ Γ) :=
  Silmaril.SSA.IndexedProducts.fold_map _ _ Ty.prod Ty.prod (fun _ _ => rfl) _

def sigMap (f : S ⟶ T) : SigMap (sig S) (sig T) where
  base := Ty.base ∘ f.sort
  pop o := ⟨f.symbol o.op⟩
  eop := id
  psrc o := map_packet f o.profile.operand
  ptrg o := map_packet f o.profile.result
  esrc e := nomatch e
  etrg e := nomatch e

def firstOrderSignatures : Silmaril.MLIR.Institution.Signature false ⥤ Sig where
  obj := sig
  map := sigMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The composite preserves the entire pure operation profile after
reindexing the generated function sorts. -/
def nativeSignatures : Vocabulary ⥤ Sig := signatures ⋙ firstOrderSignatures

end SSA.Indexed.MLIR.Regions.Relational
