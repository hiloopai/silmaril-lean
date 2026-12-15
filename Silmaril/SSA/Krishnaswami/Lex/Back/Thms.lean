module

public import Silmaril.SSA.Krishnaswami.Lex.Back.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Lex.Back

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Back.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace Rgn

variable {Γ Δ : Ctx S} {K L N : Ctx S}

/-- A where-block whose blocks do not jump to each other is a stoup let, by (NR) and (E2)(c):
`⟦b where (ℓ(x) : {W_ℓ},)_ℓ⟧ = ⟦b⟧[⟨λx. ⟦W_ℓ⟧⟩_ℓ / k']`. -/
theorem tr_sletWh (W : LSubst S Γ N K) (b : Rgn S Γ N) :
    LEqv (sletWh N W b).tr (b.tr.ssubst W.tr) :=
  proof_tr_sletWh W b

end Rgn

namespace LTm

open Rgn

variable {Γ : Ctx S}

/-- The statement of (B2) for a label term, as an equation of records:
`Rec_t[flat_L / k] = flat_M[t/k]`. -/
theorem Round.rcd {L M : S.LTy} {t : Lbl S Γ L M} {f : LSubst S Γ (leaves M) (leaves L)}
    (h : Round (.lab M) t f) : LEqv (f.tr.ssubst (flat L)) ((flat M).ssubst t) :=
  Round.proof_rcd h

/-- `Rec_t[flat_L / k] = flat_M[t/k]` in a context with one more variable. -/
theorem Round.rcd_wk {L M : S.LTy} {t : Lbl S Γ L M} {f : LSubst S Γ (leaves M) (leaves L)}
    (h : Round (.lab M) t f) {B : S.Ty} :
    LEqv (f.tr.wk.ssubst (flat L)) ((flat M).ssubst (t.wk (B := B))) :=
  Round.proof_rcd_wk h

end LTm

namespace LEqv

open Rgn

variable {Γ : Ctx S}

/-- In the fix clause of (B2): the record `flat_{L' & M}[θ/k']`, for the pair `θ` substituted
in `T`, is the restriction of `fst k ⋆ flat_M[snd k/k]` to `N_out, N_in`. -/
theorem flat_prod_ssubst (K : Ctx S) (L' M : S.LTy) :
    LEqv
      ((flat (.prod L' M)).ssubst
        (pair ((unflat L').ssubst (rstr Ren.appL (fst stoup)))
          (snd (stoup : Lbl S Γ (.prod (lty (leaves L' ++ K)) M) _))))
      (rstr (Ren.appLift (leaves M) Ren.appL)
        (cat (leaves M) (fst stoup) ((flat M).ssubst (snd stoup)))) :=
  proof_flat_prod_ssubst K L' M

/-- In the fix clause of (B2): the record of the inner where-block,
`F_in = flat_M[fix unflat_L'[k₁|_N_out / k] (k'. t) / k]`, by (Pres) along `flat_M`, (E2)(c)
and fix-nat. -/
theorem whFix_back_fix {K : Ctx S} {L' M : S.LTy} (t : Lbl S Γ (.prod L' M) M)
    (ft : LSubst S Γ (leaves M) (leaves M ++ leaves L'))
    (ht : ∀ ⦃A : S.Ty⦄ (m : Var (leaves M) A),
      LEqv (.lam ((ft m).tr.ssubst (flat (.prod L' M)))) (leaf m t)) :
    LEqv
      (whFix (leaves M) fun _ m =>
        ((ft m).lren (Ren.appLift (leaves M) (Ren.appL (K := K)))).tr)
      ((flat M).ssubst (.fix ((unflat L').ssubst (rstr Ren.appL .stoup)) t)) :=
  proof_whFix_back_fix t ft ht

end LEqv

namespace LTm

open Rgn

variable {Γ : Ctx S}

theorem back_pair_appL {L M₁ M₂ : S.LTy} (t : Lbl S Γ L M₁) (s : Lbl S Γ L M₂) {A : S.Ty}
    (y : Var (leaves M₂) A) : (pair t s).back y.appL = s.back y :=
  proof_back_pair_appL t s y

theorem back_pair_appR {L M₁ M₂ : S.LTy} (t : Lbl S Γ L M₁) (s : Lbl S Γ L M₂) {A : S.Ty}
    (y : Var (leaves M₁) A) : (pair t s).back (Var.appR (leaves M₂) y) = t.back y :=
  proof_back_pair_appR t s y

/-- `u[v/x][flat_L / k] = u[flat_L / k][v/x]`. -/
theorem subst₁_ssubst_flat {L : S.LTy} {P : S.CTy} {A : S.Ty}
    (u : LTm S (A :: Γ) (lty (leaves L)) P) (v : Tm S .pure Γ A) :
    (u.subst₁ v).ssubst (flat L) = (u.ssubst (flat L)).subst₁ v :=
  proof_subst₁_ssubst_flat u v

/-- The fix clause of (B2). -/
theorem round_fix {L L' M : S.LTy} (s : Lbl S Γ L L') (t : Lbl S Γ (.prod L' M) M)
    (ihs : Round (.lab L') s s.back) (iht : Round (.lab M) t t.back) :
    Round (.lab M) (fix s t) (backFix s.back t.back) :=
  proof_round_fix s t ihs iht

/-- (B2), ssa.md §2.8, for regions and label terms at once. -/
theorem back_round {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (u : LTm S Γ L P) : Round P u u.back :=
  proof_back_round u

/-- (B2), ssa.md §2.8, for regions: `⟦B(r)⟧[flat_L / k] = r`. -/
theorem tr_back {L : S.LTy} (r : Reg S Γ L) : LEqv (r.backRgn.tr.ssubst (flat L)) r :=
  proof_tr_back r

/-- (B2), ssa.md §2.8, for label terms: `λx. ⟦fam(t)_m⟧[flat_L / k] = m(t)` for every leaf `m`
of `M`. -/
theorem tr_back_fam {L M : S.LTy} (t : Lbl S Γ L M) {A : S.Ty} (m : Var (leaves M) A) :
    LEqv (.lam ((t.fam m).tr.ssubst (flat L))) (leaf m t) :=
  back_round t m

/-- (B2), ssa.md §2.8, for label terms, as in its proof: `Rec_t[flat_L / k] = flat_M[t/k]`. -/
theorem tr_back_rcd {L M : S.LTy} (t : Lbl S Γ L M) :
    LEqv ((LSubst.tr t.fam).ssubst (flat L)) ((flat M).ssubst t) :=
  (back_round t).rcd

end LTm

theorem Ren.ofLty_toLty : (K : Ctx S) → {A : S.Ty} → (x : Var K A) →
    Ren.ofLty K (Ren.toLty K x) = x
  | _ :: _, _, .z => rfl
  | _ :: K, _, .s x => congrArg Var.s (Ren.ofLty_toLty K x)

theorem Ren.toLty_ofLty : (K : Ctx S) → {A : S.Ty} → (x : Var (leaves (lty K)) A) →
    Ren.toLty K (Ren.ofLty K x) = x
  | [], _, x => nomatch x
  | _ :: _, _, .z => rfl
  | _ :: K, _, .s x => congrArg Var.s (Ren.toLty_ofLty K x)

/-- `leaves(k : ⟦K⟧)` is `K`. -/
theorem leaves_lty : (K : Ctx S) → leaves (lty K) = K :=
  proof_leaves_lty

/-- The projection along the leaf of `⟦K⟧` at the position of `ℓ` is `π_ℓ`. -/
theorem LTm.leaf_lty {Γ : Ctx S} {L : S.LTy} : (K : Ctx S) → {A : S.Ty} →
    (x : Var (leaves (lty K)) A) → (t : Lbl S Γ L (lty K)) → leaf x t = proj (Ren.ofLty K x) t :=
  LTm.proof_leaf_lty

/-- `flat_⟦K⟧ = ⟨π_ℓ(k)⟩_ℓ`, the restriction of `k` along the identification of the leaves of
`⟦K⟧` with the labels of `K`; so `flat_⟦K⟧ = k` up to that identification. -/
theorem LTm.flat_lty {Γ : Ctx S} (K : Ctx S) :
    (flat (lty K) : Lbl S Γ _ _) = rstr (Ren.ofLty K) stoup :=
  LTm.proof_flat_lty K

namespace Rgn

variable {Γ : Ctx S} {K : Ctx S}

/-- (B3), ssa.md §2.8: `B(⟦r⟧) ≈ r`, when each label of `K` is identified with the leaf of
`⟦K⟧` at its position. -/
theorem back_tr (r : Rgn S Γ K) : Eqv (r.tr.backRgn.lren (Ren.ofLty K)) r :=
  proof_back_tr r

theorem _root_.SSA.Ren.appLift_id : (N : Ctx S) → Ren.appLift N (Ren.id K) = Ren.id (N ++ K) :=
  _root_.SSA.Ren.proof_appLift_id

theorem lren_id (r : Rgn S Γ K) : r.lren (Ren.id K) = r :=
  proof_lren_id r

theorem _root_.SSA.Var.s_heq {K K' : Ctx S} {A B : S.Ty} (e : K' = K) {y : Var K' A}
    {y' : Var K A} (h : HEq y y') : HEq (Var.s (B := B) y) (Var.s (B := B) y') :=
  _root_.SSA.Var.proof_s_heq e h

theorem _root_.SSA.Var.z_heq {K K' : Ctx S} {A : S.Ty} (e : K' = K) :
    HEq (Var.z : Var (A :: K') A) (Var.z : Var (A :: K) A) :=
  _root_.SSA.Var.proof_z_heq e

/-- The identification `Ren.ofLty` is the identity along `leaves_lty`. -/
theorem _root_.SSA.Ren.ofLty_heq : (K : Ctx S) → ∀ ⦃A : S.Ty⦄ (x : Var (leaves (lty K)) A),
    HEq (Ren.ofLty K x) x :=
  @_root_.SSA.Ren.proof_ofLty_heq S

/-- (B3) with the identification of label contexts as a cast along `leaves_lty`. -/
theorem back_tr' (r : Rgn S Γ K) : Eqv (leaves_lty K ▸ r.tr.backRgn) r :=
  proof_back_tr' r

end Rgn

end SSA
