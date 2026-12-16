module

public import Silmaril.SSA.Krishnaswami599.Sig.LTmMap.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.ETmMap.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Sig.LTmMap

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/LTmMap.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

variable {S S' : Sig}

namespace LTm

variable {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy} {A A' B C : S.Ty}

variable (h : Sig.Hom S S')

/-- The inclusion in the erased terms of a cast. -/
theorem toE_castHead {𝒩 : S.ThrDes} (e : A = A') (t : LTm S (A :: Γ) L P) :
    (_root_.SSA.LTm.castHead e t).toDesignated 𝒩 = ETm.castHead e (t.toDesignated 𝒩) :=
  proof_toE_castHead e t

/-- **The renaming commutes with the inclusion of λ_lab in the erased terms.** -/
theorem toE_map (𝒩 : S.ThrDes) (u : LTm S Γ L P) :
    (u.map h).toDesignated (h.thr 𝒩) = (u.toDesignated 𝒩).map h :=
  proof_toE_map h 𝒩 u

end LTm

/-- An erased term that is a term of λ_lab is renamed to the renaming of that term. -/
theorem ETm.toL_map (h : Sig.Hom S S') {𝒩 : S.ThrDes} {Γ : Ctx S} {L : S.LTy} {P : S.CTy}
    {e : ETm 𝒩 Γ L P} {u : LTm S Γ L P} (he : e.toL = some u) :
    (e.map h).toL = some (u.map h) := by
  rw [ETm.toL_eq_some he, ← LTm.toE_map, ETm.toL_toE]

end SSA.Designated
