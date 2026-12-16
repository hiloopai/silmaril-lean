module

public import Silmaril.SSA.RefinedConcurrent.Defs

/-!
# Semantic substitution

Extends Neel Krishnaswami's *ssa-v2*, §6.1 of `notes/concurrent/theorems.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-refined-concurrent.md`.
-/

public section

namespace SSA.RefinedConcurrent.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {𝓔 : CEffAlg T} {Es : EffSem I} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
  {μ : Mode} {t : CTm T Γ l (.lab k)} {Q : CAssn T Γ} {ε : 𝓔.E Γ}

/-- Semantic substitution keeps safety in the given mode and all the
    predicates of the given effect, including across read-only invariants. -/
theorem valid_region (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {r : CTm T Γ k .reg} (ht : (CJudg.lab (𝓔 := 𝓔) μ L t M).Valid Es)
    (hr : (CJudg.reg μ M r Q ε).Valid Es) :
    (CJudg.reg μ L (r.ssubst t) Q ε).Valid Es := by
  have he := CEffReg.slet hW ht.2 hr.2
  refine ⟨?_, ?_⟩
  · cases μ with
    | part =>
      simpa only [CJudg.Safe, CValidReg, CTm.den_ssubst] using CValidReg.slet hE hW ht.1 hr.1
    | tot =>
      simpa only [CJudg.Safe, CValidRegT, CTm.den_ssubst] using CValidRegT.slet hE hW ht.1 hr.1
  · simpa only [CJudg.Eff, CEffReg, CTm.den_ssubst] using he

theorem valid_label (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {m : S.LTy} {K : LTyR T.parts Γ m} {s : CTm T Γ k (.lab m)}
    (ht : (CJudg.lab (𝓔 := 𝓔) μ L t M).Valid Es)
    (hs : (CJudg.lab (𝓔 := 𝓔) μ M s K).Valid Es) :
    (CJudg.lab (𝓔 := 𝓔) μ L (s.ssubst t) K).Valid Es := by
  have he := CEffLab.slet hW ht.2 hs.2
  refine ⟨?_, ?_⟩
  · cases μ with
    | part =>
      simpa only [CJudg.Safe, CValidLab, CTm.den_ssubst] using CValidLab.slet hE hW ht.1 hs.1
    | tot =>
      simpa only [CJudg.Safe, CValidLabT, CTm.den_ssubst] using CValidLabT.slet hE hW ht.1 hs.1
  · simpa only [CJudg.Eff, CEffLab, CTm.den_ssubst] using he

end SSA.RefinedConcurrent.Proofs
