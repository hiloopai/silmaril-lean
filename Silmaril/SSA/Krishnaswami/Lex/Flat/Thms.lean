module

public import Silmaril.SSA.Krishnaswami.Lex.Flat.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Lex.Flat

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Flat.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm

namespace LTm

variable {Γ Δ : Ctx S} {L L₀ : S.LTy}

theorem leaf_ssubst : {M : S.LTy} → {A : S.Ty} → (x : Var (leaves M) A) →
    (t : Lbl S Γ L M) → (θ : Lbl S Γ L₀ L) → (leaf x t).ssubst θ = leaf x (t.ssubst θ) :=
  @proof_leaf_ssubst S Γ L L₀

theorem leaf_ren : {M : S.LTy} → {A : S.Ty} → (x : Var (leaves M) A) →
    (t : Lbl S Γ L M) → (ρ : Ren Γ Δ) → (leaf x t).ren ρ = leaf x (t.ren ρ) :=
  @proof_leaf_ren S Γ Δ L

theorem Pure.leaf : {M : S.LTy} → {A : S.Ty} → (x : Var (leaves M) A) →
    {t : Lbl S Γ L M} → t.Pure → (leaf x t).Pure :=
  @Pure.proof_leaf S Γ L

theorem flat_ren (L : S.LTy) (ρ : Ren Γ Δ) : (flat L : Lbl S Γ L _).ren ρ = flat L := by
  simp only [flat, rcd_ren, leaf_ren, LTm.ren]

theorem flat_wk (L : S.LTy) {B : S.Ty} : (flat L : Lbl S Γ L _).wk (B := B) = flat L :=
  flat_ren L _

theorem unflat_ren : (L : S.LTy) → (ρ : Ren Γ Δ) →
    (unflat L : Lbl S Γ _ L).ren ρ = unflat L :=
  proof_unflat_ren

theorem unflat_wk (L : S.LTy) {B : S.Ty} : (unflat L : Lbl S Γ _ L).wk (B := B) = unflat L :=
  unflat_ren L _

/-- `flat_L` is pure. -/
theorem Pure.flat (L : S.LTy) : (flat L : Lbl S Γ L _).Pure :=
  Pure.rcd _ fun _ x => Pure.leaf x .stoup

/-- `flat_M[t/k] = ⟨m(t)⟩_m`. -/
theorem flat_ssubst {M : S.LTy} (t : Lbl S Γ L M) :
    (flat M).ssubst t = rcd (leaves M) fun _ x => leaf x t := by
  simp only [flat, rcd_ssubst, leaf_ssubst, LTm.ssubst]

end LTm

namespace LEqv

variable {Γ : Ctx S} {L L₀ : S.LTy}

theorem leaf_congr : {M : S.LTy} → {A : S.Ty} → (x : Var (leaves M) A) →
    {t t' : Lbl S Γ L M} → LEqv t t' → LEqv (leaf x t) (leaf x t') :=
  @proof_leaf_congr S Γ L

/-- The components of `flat_M[t/k]`: `π_m(flat_M[t/k]) = m(t)`. -/
theorem proj_flat_ssubst {M : S.LTy} {A : S.Ty} (x : Var (leaves M) A) (t : Lbl S Γ L M) :
    LEqv (proj x ((flat M).ssubst t)) (leaf x t) := by
  rw [flat_ssubst]; exact proj_rcd x _

/-- The components of `flat_M`: `π_m(flat_M) = m(k)`. -/
theorem proj_flat {M : S.LTy} {A : S.Ty} (x : Var (leaves M) A) :
    LEqv (proj x (flat M : Lbl S Γ M _)) (leaf x stoup) :=
  proof_proj_flat x

/-- (Flat), first statement: `p(unflat_L) = π_p(k)` for every leaf `p`. -/
theorem leaf_unflat : {M : S.LTy} → {A : S.Ty} → (x : Var (leaves M) A) →
    LEqv (leaf x (unflat M : Lbl S Γ _ M)) (proj x stoup) :=
  @proof_leaf_unflat S Γ

/-- (Flat), second statement: label terms `t, t' : M` with `p(t) = p(t')` for every leaf `p`
are equal. -/
theorem leaf_ext : (M : S.LTy) → {t t' : Lbl S Γ L M} →
    (∀ ⦃A : S.Ty⦄ (x : Var (leaves M) A), LEqv (leaf x t) (leaf x t')) → LEqv t t' :=
  proof_leaf_ext

/-- (Flat): `unflat_L[flat_L / k] = k`. -/
theorem unflat_flat (M : S.LTy) :
    LEqv ((unflat M).ssubst (flat M)) (stoup : Lbl S Γ M M) :=
  proof_unflat_flat M

/-- (Flat): `flat_L[unflat_L / k] = k`. -/
theorem flat_unflat (M : S.LTy) :
    LEqv ((flat M).ssubst (unflat M)) (stoup : Lbl S Γ (lty (leaves M)) _) :=
  rcd_ext (leaves M) fun _ x => (proj_flat_ssubst x _).trans (leaf_unflat x)

end LEqv

end SSA
