module

public import Silmaril.SSA.Krishnaswami.Lex.RulesFix.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Lex.RulesFix

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/RulesFix.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace LEqv

variable {Γ : Ctx S} {K N M : Ctx S}

/-! ## codiag -/

/-- codiag for the record of blocks: the blocks `ℓᵢ(x) : {br κᵢ x where (κⱼ(y) : {sⱼ},)ⱼ}` and
the blocks `ℓⱼ(y) : {[ℓ/κ]sⱼ}` have the same record. -/
theorem whFix_codiag (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ (N ++ K)))) :
    LEqv (whFix N fun _ x => .app (proj x (whFix N w)).wk (.var .z))
      (whFix N fun _ y => (w y).ssubst (rstr (Ren.contr N) .stoup)) :=
  proof_whFix_codiag w

/-! ## dinat -/

theorem rcd_lam_ssubst {Q L₀ : S.LTy} (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) Q)
    (θ : Lbl S Γ L₀ Q) : (rcd N fun _ x => .lam (w x)).ssubst θ = lamRcd N w θ :=
  proof_rcd_lam_ssubst w θ

theorem whFix_dinat_aux (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (M ++ K)))
    (v : ∀ ⦃B : S.Ty⦄, Var M B → Reg S (B :: Γ) (lty (N ++ K))) :
    LEqv (whFix N fun _ x => (w x).ssubst
        (cat M (rstr (Ren.appR N) .stoup) (rcd M fun _ y => .lam (v y))).wk)
      (fix stoup ((lamRcd N w (cat M (fst stoup) (snd stoup))).ssubst
        (pair (fst stoup) (lamRcd M v (cat N (fst stoup) (snd stoup)))))) :=
  proof_whFix_dinat_aux w v

/-- dinat for the record of blocks, from (Dinat): with `S = ⟨λxᵢ. wᵢ⟩ᵢ` and `T = ⟨λyⱼ. vⱼ⟩ⱼ`,
`fix k (k. S[⟨fst k, T⟩/k]) = S[⟨k, fix k (k. T[⟨fst k, S⟩/k])⟩/k]`. -/
theorem whFix_dinat (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (M ++ K)))
    (v : ∀ ⦃B : S.Ty⦄, Var M B → Reg S (B :: Γ) (lty (N ++ K))) :
    LEqv (whFix N fun _ x => (w x).ssubst
        (cat M (rstr (Ren.appR N) .stoup) (rcd M fun _ y => .lam (v y))).wk)
      ((rcd N fun _ x => .lam (w x)).ssubst (cat M .stoup (whFix M fun _ y => (v y).ssubst
        (cat N (rstr (Ren.appR M) .stoup) (rcd N fun _ x => .lam (w x))).wk))) :=
  proof_whFix_dinat w v

end LEqv

namespace Rgn

variable {Γ : Ctx S} {L N M : Ctx S}

/-- codiag, ssa.md §2.7:
`r where (ℓᵢ(x) : {br κᵢ x where (κⱼ(y) : {sⱼ},)ⱼ},)ᵢ ≈ r where (ℓⱼ(y) : {[ℓ/κ]sⱼ},)ⱼ`. -/
theorem codiag (r : Rgn S Γ (N ++ L))
    (s : ∀ ⦃B : S.Ty⦄, Var N B → Rgn S (B :: Γ) (N ++ (N ++ L))) :
    Eqv (wh N r fun _ x => wh N (br x.appL (.var .z)) fun _ y => (s y).ren Ren.wk.lift)
      (wh N r fun _ y => (s y).lren (Ren.contr N)) :=
  proof_codiag r s

theorem LSubst.tr_ext (M : Ctx S) (σ : ∀ ⦃A : S.Ty⦄, Var N A → Rgn S (A :: Γ) (M ++ L)) :
    LEqv (LSubst.ext M σ).tr
      (cat N (rstr (Ren.appR M) .stoup) (rcd N fun _ x => .lam (σ x).tr)) :=
  LSubst.proof_tr_ext M σ

theorem dinat_blocks (σ : ∀ ⦃A : S.Ty⦄, Var N A → Rgn S (A :: Γ) (M ++ L))
    (t : ∀ ⦃B : S.Ty⦄, Var M B → Rgn S (B :: Γ) (N ++ L)) :
    LEqv (whFix M fun _ y => ((t y).lsubst (LSubst.ext M σ).wk).tr)
      (whFix M fun _ y => (t y).tr.ssubst
        (cat N (rstr (Ren.appR M) .stoup) (rcd N fun _ x => .lam (σ x).tr)).wk) :=
  proof_dinat_blocks σ t

/-- dinat, ssa.md §2.7:
`([σ]r) where (κⱼ(xⱼ) : {[σ]tⱼ},)ⱼ ≈ r where (ℓᵢ(xᵢ) : {[τ]σᵢ},)ᵢ`, where `σ` sends the `ℓᵢ` to
regions over the `κⱼ`, and `τ` sends `κⱼ` to `tⱼ`; both are the identity on `L`. -/
theorem dinat (r : Rgn S Γ (N ++ L)) (σ : ∀ ⦃A : S.Ty⦄, Var N A → Rgn S (A :: Γ) (M ++ L))
    (t : ∀ ⦃B : S.Ty⦄, Var M B → Rgn S (B :: Γ) (N ++ L)) :
    Eqv (wh M (r.lsubst (LSubst.ext M σ)) fun _ y => (t y).lsubst (LSubst.ext M σ).wk)
      (wh N r fun _ x => (σ x).lsubst (LSubst.ext N t).wk) :=
  proof_dinat r σ t

end Rgn

end SSA
