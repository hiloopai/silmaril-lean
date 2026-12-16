module

public import Silmaril.SSA.IndexedConcurrent.Semantics

/-!
# Ordered exits, their assertions and their effects

In Neel Krishnaswami's model a label product accepts a disjoint
sum of inputs. Refinements follow the shape of the same product.
-/

@[expose] public section

namespace SSA.Indexed

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

variable {n : Nat} {Γ : Ctx S}

def labelAt (I : Model 𝔸 S W) (A : Fin n → S.LTy) (i : Fin n) :
    I.lab (A i) → I.lab (labels.fold A) :=
  labels.tag (P := I.lab) Sum.inl Sum.inr A i

def dataAt (I : Model 𝔸 S W) (A : Fin n → S.Ty) (i : Fin n) :
    I.ty (A i) → I.ty (sum.fold A) :=
  sum.tag (P := I.ty) Sum.inl Sum.inr A i

/-- The same operation applies to refinements over the owned parts of a thread model. -/
def refinements (A : Fin n → S.LTy) (K : ∀ i, LTyR I Γ (A i)) : LTyR I Γ (labels.fold A) :=
  labels.pack (P := LTyR I Γ) .top LTyR.prod A K

end SSA.Indexed
