module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Thms
public import Silmaril.Calculi.SSABridge.Relational.Thms

/-!
# Interpreting packet operations in Neel Krishnaswami's relational model

The generated isolated-region vocabulary is a special case of this
construction for all first-order MLIR signatures.
-/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions.Relational

open CategoryTheory
open Silmaril.MLIR.Institution (Model Assignment)
open Silmaril.MLIRSSA (sig packet)

variable {S : Silmaril.MLIR.Institution.Signature false}

/-- Convert an ordered assignment into the semantic product of the
intrinsic packet type. Singleton packets have no padding. -/
def fields (V : S.Ty → Type) :
    {n : Nat} → (Γ : Fin n → S.Ty) → Assignment V Γ ≃ (packet Γ).interp V
  | 0, Γ => Equiv.equivPUnit (Assignment V Γ)
  | 1, Γ => Equiv.piUnique (V ∘ Γ)
  | _ + 2, Γ => (Fin.consEquiv (V ∘ Γ)).symm.trans
      ((Equiv.refl _).prodCongr (fields V (Fin.tail Γ)))

/-- The pure symbols keep the whole operand and result packets.
The first-order signature has no effectful symbols. -/
def interp (M : Model S) : Interp (sig S) TypeModel.rel.{0} where
  base := M.carrier
  pop o := ↾fun x => fields M.carrier o.profile.result
    (M.op o.op ((fields M.carrier o.profile.operand).symm x) (fun r => Fin.elim0 r))
  eop f := nomatch f

/-- Every environment in the intrinsic single-packet context arises this way. -/
def input {n : Nat} (M : Model S) (Γ : Fin n → S.Ty) :
    Assignment M.carrier Γ ≃ (interp M).ctx [packet Γ] :=
  (fields M.carrier Γ).trans (Equiv.punitProd _).symm

def branch {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}
    (u : Silmaril.MLIR.Institution.Block S Γ Δ) : Rgn (sig S) [packet Γ] [packet Δ] :=
  .br .z (Silmaril.MLIRSSA.block u)

end SSA.Indexed.MLIR.Regions.Relational
