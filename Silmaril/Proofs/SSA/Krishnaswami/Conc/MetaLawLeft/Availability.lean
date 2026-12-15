module

public import Silmaril.SSA.Krishnaswami.Conc.MetaBetaLab.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLawLeft.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

theorem proof_availNuAt_smul {A : S.Ty} (Q : Assn I (A :: .base I.loc :: Γ))
    (π : FinPerm 𝔸) (γ : I.env Γ) (f : LPart 𝔸 W T.Fml)
    (hf : ∀ l : 𝔸, l ∉ supp (𝔸 := 𝔸) γ → l ∉ supp (𝔸 := 𝔸) f.1.1 →
      ∃ (a : I.ty A) (p : W),
        p ∈ Q.sat (((γ, I.ofName l), a) : I.env (A :: .base I.loc :: Γ)) ∧ ∃ wp, Join f.1.1 p wp)
    (l : 𝔸) (hl : l ∉ supp (𝔸 := 𝔸) (π • γ)) (hl' : l ∉ supp (𝔸 := 𝔸) (π • f.1.1)) :
    ∃ (a : I.ty A) (p : W),
      p ∈ Q.sat (((π • γ, I.ofName l), a) : I.env (A :: .base I.loc :: Γ)) ∧
      ∃ wp, Join (π • f.1.1) p wp := by
  have h1 : π⁻¹ l ∉ supp (𝔸 := 𝔸) γ := fun h => hl (mem_supp_smul.2 h)
  have h2 : π⁻¹ l ∉ supp (𝔸 := 𝔸) f.1.1 := fun h => hl' (mem_supp_smul.2 h)
  obtain ⟨a, p, hp, wp, hj⟩ := hf (π⁻¹ l) h1 h2
  refine ⟨π • a, π • p, ?_, π • wp, NomSepAlg.join_smul π hj⟩
  have h := Q.smul_mem π (((γ, I.ofName (π⁻¹ l)), a) : I.env (A :: .base I.loc :: Γ)) p hp
  have e : π • I.ofName (π⁻¹ l) = I.ofName l := by
    rw [← I.ofName_smul]
    simp
  rw [← e]
  exact h

end Ref

end SSA
