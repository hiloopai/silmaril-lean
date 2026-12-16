module

public import Silmaril.SSA.MLIRSSA.CF.Blocks.Thms
public import Silmaril.SSA.CalculusInstitution.Interpretation

/-! MLIR word alphabets as signatures in Krishnaswami's calculus institution. -/

@[expose] public section

namespace Silmaril.MLIRSSA.CF

open MLIR.Pure (OpSignature)
open CategoryTheory SSA.CalculusInstitution

variable {O P : OpSignature}

def Prim.map (f : O ⟶ P) : Prim O → Prim P
  | .op p => .op (f _ _ p)
  | .test => .test

def sigMap (f : O ⟶ P) : SigMap (vocab O) (vocab P) where
  base := SSA.Ty.base
  pop := Prim.map f
  eop := id
  psrc p := by cases p <;> exact substTy_id _
  ptrg p := by cases p <;> exact substTy_id _
  esrc e := nomatch e
  etrg e := nomatch e

/-- All maps between the packed signatures which fix word sorts. There
is deliberately no restriction on the primitive map. -/
abbrev WordMap (O P : OpSignature) :=
  { f : SigMap (vocab O) (vocab P) // f.base = SSA.Ty.base }

def toWordMap (f : O ⟶ P) : WordMap O P := ⟨sigMap f, rfl⟩

def signatures : OpSignature ⥤ SSA.Sig where
  obj := vocab
  map := sigMap
  map_id _ := SigMap.ext rfl (funext fun p => by cases p <;> rfl) rfl
  map_comp _ _ := SigMap.ext rfl (funext fun p => by cases p <;> rfl) rfl

end Silmaril.MLIRSSA.CF
