module

public import Silmaril.SSA.Krishnaswami.Lex.Flat.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Flat.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open LTm

namespace LTm

variable {Γ Δ : Ctx S} {L L₀ : S.LTy}

theorem proof_leaf_ssubst : {M : S.LTy} → {A : S.Ty} → (x : Var (leaves M) A) →
    (t : Lbl S Γ L M) → (θ : Lbl S Γ L₀ L) → (leaf x t).ssubst θ = leaf x (t.ssubst θ)
  | .arr _, _, .z, _, _ => rfl
  | .arr _, _, .s x, _, _ => nomatch x
  | .prod M₁ M₂, _, x, t, θ =>
      Var.appCases (leaves M₂)
        (motive := fun x => (leaf (M := .prod M₁ M₂) x t).ssubst θ =
          leaf (M := .prod M₁ M₂) x (t.ssubst θ))
        (fun y => by rw [leaf_appL, leaf_appL]; exact proof_leaf_ssubst y (snd t) θ)
        (fun y => by rw [leaf_appR, leaf_appR]; exact proof_leaf_ssubst y (fst t) θ) x
  | .top, _, x, _, _ => nomatch x

theorem proof_leaf_ren : {M : S.LTy} → {A : S.Ty} → (x : Var (leaves M) A) →
    (t : Lbl S Γ L M) → (ρ : Ren Γ Δ) → (leaf x t).ren ρ = leaf x (t.ren ρ)
  | .arr _, _, .z, _, _ => rfl
  | .arr _, _, .s x, _, _ => nomatch x
  | .prod M₁ M₂, _, x, t, ρ =>
      Var.appCases (leaves M₂)
        (motive := fun x => (leaf (M := .prod M₁ M₂) x t).ren ρ =
          leaf (M := .prod M₁ M₂) x (t.ren ρ))
        (fun y => by rw [leaf_appL, leaf_appL]; exact proof_leaf_ren y (snd t) ρ)
        (fun y => by rw [leaf_appR, leaf_appR]; exact proof_leaf_ren y (fst t) ρ) x
  | .top, _, x, _, _ => nomatch x

theorem Pure.proof_leaf : {M : S.LTy} → {A : S.Ty} → (x : Var (leaves M) A) →
    {t : Lbl S Γ L M} → t.Pure → (leaf x t).Pure
  | .arr _, _, .z, _, h => h
  | .arr _, _, .s x, _, _ => nomatch x
  | .prod M₁ M₂, _, x, t, h =>
      Var.appCases (leaves M₂) (motive := fun x => (LTm.leaf (M := .prod M₁ M₂) x t).Pure)
        (fun y => by rw [leaf_appL]; exact Pure.proof_leaf y (.snd h))
        (fun y => by rw [leaf_appR]; exact Pure.proof_leaf y (.fst h)) x
  | .top, _, x, _, _ => nomatch x

theorem proof_unflat_ren : (L : S.LTy) → (ρ : Ren Γ Δ) →
    (unflat L : Lbl S Γ _ L).ren ρ = unflat L
  | .arr _, _ => rfl
  | .prod L M, ρ => by
      simp only [unflat, LTm.ren, ren_ssubst, proof_unflat_ren L, proof_unflat_ren M, rstr_ren]
  | .top, _ => rfl

end LTm

namespace LEqv

variable {Γ : Ctx S} {L L₀ : S.LTy}

theorem proof_leaf_congr : {M : S.LTy} → {A : S.Ty} → (x : Var (leaves M) A) →
    {t t' : Lbl S Γ L M} → LEqv t t' → LEqv (leaf x t) (leaf x t')
  | .arr _, _, .z, _, _, h => h
  | .arr _, _, .s x, _, _, _ => nomatch x
  | .prod M₁ M₂, _, x, t, t', h =>
      Var.appCases (leaves M₂)
        (motive := fun x => LEqv (leaf (M := .prod M₁ M₂) x t) (leaf (M := .prod M₁ M₂) x t'))
        (fun y => by rw [leaf_appL, leaf_appL]; exact proof_leaf_congr y (.snd_congr h))
        (fun y => by rw [leaf_appR, leaf_appR]; exact proof_leaf_congr y (.fst_congr h)) x
  | .top, _, x, _, _, _ => nomatch x

theorem proof_proj_flat {M : S.LTy} {A : S.Ty} (x : Var (leaves M) A) :
    LEqv (proj x (flat M : Lbl S Γ M _)) (leaf x stoup) :=
  proj_rcd x _

theorem proof_leaf_unflat : {M : S.LTy} → {A : S.Ty} → (x : Var (leaves M) A) →
    LEqv (leaf x (unflat M : Lbl S Γ _ M)) (proj x stoup)
  | .arr _, _, .z => .refl _
  | .arr _, _, .s x => nomatch x
  | .prod M₁ M₂, _, x =>
      Var.appCases (leaves M₂)
        (motive := fun x => LEqv (leaf x (unflat (.prod M₁ M₂) : Lbl S Γ _ _)) (proj x stoup))
        (fun y => by
          rw [leaf_appL]
          refine (proof_leaf_congr y (LEqv.snd_pair _ _)).trans ?_
          rw [← proof_leaf_ssubst]
          refine ((proof_leaf_unflat y).ssubst_left _).trans ?_
          rw [proj_ssubst, LTm.stoup_ssubst]
          exact proj_rstr Ren.appL _ y)
        (fun y => by
          rw [leaf_appR]
          refine (proof_leaf_congr y (LEqv.fst_pair _ _)).trans ?_
          rw [← proof_leaf_ssubst]
          refine ((proof_leaf_unflat y).ssubst_left _).trans ?_
          rw [proj_ssubst, LTm.stoup_ssubst]
          exact proj_rstr (Ren.appR (leaves M₂)) _ y) x
  | .top, _, x => nomatch x

theorem proof_leaf_ext : (M : S.LTy) → {t t' : Lbl S Γ L M} →
    (∀ ⦃A : S.Ty⦄ (x : Var (leaves M) A), LEqv (leaf x t) (leaf x t')) → LEqv t t'
  | .arr _, _, _, h => h .z
  | .prod M₁ M₂, t, t', h =>
      (LEqv.pair_eta t).symm.trans
        ((LEqv.pair_congr
          (proof_leaf_ext M₁ fun _ y => by
            have e := h (Var.appR (leaves M₂) y)
            rwa [leaf_appR, leaf_appR] at e)
          (proof_leaf_ext M₂ fun _ y => by
            have e := h y.appL
            rwa [leaf_appL, leaf_appL] at e)).trans (LEqv.pair_eta t'))
  | .top, t, t', _ => (LEqv.top_eta t).trans (LEqv.top_eta t').symm

theorem proof_unflat_flat (M : S.LTy) :
    LEqv ((unflat M).ssubst (flat M)) (stoup : Lbl S Γ M M) :=
  proof_leaf_ext M fun _ x => by
    rw [← proof_leaf_ssubst]
    refine ((proof_leaf_unflat x).ssubst_left _).trans ?_
    rw [proj_ssubst, LTm.stoup_ssubst]
    exact proof_proj_flat x

end LEqv

end SSA
