module

public import Silmaril.SSA.Krishnaswami599.Sig.LTmMap.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.ETmMap.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/LTmMap.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

variable {S S' : Sig}

namespace LTm

variable {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy} {A A' B C : S.Ty}

variable (h : Sig.Hom S S')

theorem proof_toE_castHead {𝒩 : S.ThrDes} (e : A = A') (t : LTm S (A :: Γ) L P) :
    (_root_.SSA.LTm.castHead e t).toDesignated 𝒩 = ETm.castHead e (t.toDesignated 𝒩) := by
  subst e
  rfl

theorem proof_toE_map (𝒩 : S.ThrDes) (u : LTm S Γ L P) :
    (u.map h).toDesignated (h.thr 𝒩) = (u.toDesignated 𝒩).map h := by
  induction u with
  | stoup => rfl
  | top => rfl
  | abort v => rfl
  | fst t ih => simp only [_root_.SSA.LTm.map, _root_.SSA.LTm.toDesignated, ETm.map, ih]
  | snd t ih => simp only [_root_.SSA.LTm.map, _root_.SSA.LTm.toDesignated, ETm.map, ih]
  | pair t s ih₁ ih₂ => simp only [_root_.SSA.LTm.map, _root_.SSA.LTm.toDesignated, ETm.map, ih₁, ih₂]
  | lam r ih => simp only [_root_.SSA.LTm.map, _root_.SSA.LTm.toDesignated, ETm.map, ih]
  | fix s t ih₁ ih₂ => simp only [_root_.SSA.LTm.map, _root_.SSA.LTm.toDesignated, ETm.map, ih₁, ih₂]
  | app t v ih => simp only [_root_.SSA.LTm.map, _root_.SSA.LTm.toDesignated, ETm.map, ih]
  | let_ v r ih => simp only [_root_.SSA.LTm.map, _root_.SSA.LTm.toDesignated, ETm.map, ih]
  | op f v r ih => simp only [_root_.SSA.LTm.map, _root_.SSA.LTm.toDesignated, ETm.map, ih, proof_toE_castHead]
  | letpair v r ih => simp only [_root_.SSA.LTm.map, _root_.SSA.LTm.toDesignated, ETm.map, ih]
  | case v r₁ r₂ ih₁ ih₂ => simp only [_root_.SSA.LTm.map, _root_.SSA.LTm.toDesignated, ETm.map, ih₁, ih₂]
  | slet t u ih₁ ih₂ => simp only [_root_.SSA.LTm.map, _root_.SSA.LTm.toDesignated, ETm.map, ih₁, ih₂]

end LTm

end SSA.Designated
