module

public import Silmaril.SSA.CalculusInstitution.Thms
public import Silmaril.SSA.Krishnaswami.Iter.Syntax.Thms

/-! # Changes of vocabulary for Neel Krishnaswami's `SSA.Sig` -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution

open CategoryTheory _root_.SSA

/-- Substitute types for base sorts, preserving the distributive type formers. -/
@[reducible]
def substTy {X Y : Type} (f : X → Ty Y) : Ty X → Ty Y
  | .base x => f x
  | .unit => .unit
  | .prod a b => .prod (substTy f a) (substTy f b)
  | .zero => .zero
  | .sum a b => .sum (substTy f a) (substTy f b)

@[simp] theorem substTy_id {X : Type} (a : Ty X) : substTy Ty.base a = a := by
  induction a <;> simp [substTy, *]

theorem substTy_comp {X Y Z : Type} (f : X → Ty Y) (g : Y → Ty Z) (a : Ty X) :
    substTy (fun x => substTy g (f x)) a = substTy g (substTy f a) := by
  induction a <;> simp [substTy, *]

/-- An instruction map preserves purity and its entire profile after type substitution.
It may identify sorts and instructions. -/
@[ext] structure SigMap (S T : Sig) where
  base : S.Base → T.Ty
  pop : S.POp → T.POp
  eop : S.EOp → T.EOp
  psrc : ∀ p, substTy base (S.psrc p) = T.psrc (pop p)
  ptrg : ∀ p, substTy base (S.ptrg p) = T.ptrg (pop p)
  esrc : ∀ f, substTy base (S.esrc f) = T.esrc (eop f)
  etrg : ∀ f, substTy base (S.etrg f) = T.etrg (eop f)

namespace SigMap

variable {S T U : Sig}

def identity (S : Sig) : SigMap S S where
  base := Ty.base
  pop := id
  eop := id
  psrc p := substTy_id (S.psrc p)
  ptrg p := substTy_id (S.ptrg p)
  esrc f := substTy_id (S.esrc f)
  etrg f := substTy_id (S.etrg f)

def comp (f : SigMap S T) (g : SigMap T U) : SigMap S U where
  base x := substTy g.base (f.base x)
  pop p := g.pop (f.pop p)
  eop e := g.eop (f.eop e)
  psrc p := by rw [substTy_comp, f.psrc, g.psrc]
  ptrg p := by rw [substTy_comp, f.ptrg, g.ptrg]
  esrc e := by rw [substTy_comp, f.esrc, g.esrc]
  etrg e := by rw [substTy_comp, f.etrg, g.etrg]

instance signatureCategory : Category.{0} Sig where
  Hom := SigMap
  id := identity
  comp := comp
  id_comp _ := rfl
  comp_id f := SigMap.ext (funext fun x => substTy_id (f.base x)) rfl rfl
  assoc f g h := SigMap.ext (funext fun x => (substTy_comp g.base h.base (f.base x)).symm) rfl rfl

end SigMap

end Silmaril.SSA.CalculusInstitution
