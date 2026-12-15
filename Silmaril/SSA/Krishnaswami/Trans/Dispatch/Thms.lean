module

public import Silmaril.SSA.Krishnaswami.Trans.Dispatch.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Trans.Dispatch

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/Dispatch.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

namespace LTm

variable {Γ Δ : Ctx S} {K K₀ : S.LTy}

/-! ## 2.2(b): dispatch and tabulation commute with the substitutions -/

/-- Renaming commutes with dispatch. -/
theorem dispatch_ren : {Γ Δ : Ctx S} → (L : S.LTy) → (v : Tm S .pure Γ L.erase) →
    (t : Lbl S Γ K L) → (ρ : Ren Γ Δ) →
    (dispatch L v t).ren ρ = dispatch L (v.ren ρ) (t.ren ρ) :=
  proof_dispatch_ren

/-- Substitution of values commutes with dispatch. -/
theorem dispatch_subst : {Γ Δ : Ctx S} → (L : S.LTy) → (v : Tm S .pure Γ L.erase) →
    (t : Lbl S Γ K L) → (σ : Subst Γ Δ) →
    (dispatch L v t).subst σ = dispatch L (v.subst σ) (t.subst σ) :=
  proof_dispatch_subst

/-- 2.2(b), first statement: `d_L(v, t)[θ/k] ≡ d_L(v, t[θ/k])`. -/
theorem dispatch_ssubst : {Γ : Ctx S} → (L : S.LTy) → (v : Tm S .pure Γ L.erase) →
    (t : Lbl S Γ K L) → (θ : Lbl S Γ K₀ K) →
    (dispatch L v t).ssubst θ = dispatch L v (t.ssubst θ) :=
  proof_dispatch_ssubst

/-- 2.2(b), second statement: `d_L(w, t)[v/w] ≡ d_L(v, t)` when `w` is not free in `t`. -/
theorem dispatch_subst₁ (L : S.LTy) (t : Lbl S Γ K L) {A : S.Ty} (w : Tm S .pure (A :: Γ) L.erase)
    (v : Tm S .pure Γ A) :
    (dispatch L w t.wk).subst₁ v = dispatch L (w.subst₁ v) t := by
  rw [subst₁, dispatch_subst]; exact congrArg _ (subst₁_wk t v)

/-- 2.2(b), second statement, for the variable itself. -/
theorem dispatch_var_subst₁ (L : S.LTy) (t : Lbl S Γ K L) (v : Tm S .pure Γ L.erase) :
    (dispatch L (.var .z) t.wk).subst₁ v = dispatch L v t := by
  rw [dispatch_subst₁]
  simp only [Tm.subst₁, Tm.subst, Subst.cons, Tm.up_pure]

/-- Weakening commutes with dispatch. -/
theorem dispatch_wk (L : S.LTy) (v : Tm S .pure Γ L.erase) (t : Lbl S Γ K L) {B : S.Ty} :
    (dispatch L v t).wk (B := B) = dispatch L v.wk t.wk :=
  dispatch_ren L v t Ren.wk

/-- Substitution of values commutes with tabulation. -/
theorem tab_subst : {Γ Δ : Ctx S} → (L : S.LTy) → (ρ : Reg S (L.erase :: Γ) K) →
    (σ : Subst Γ Δ) → (tab L ρ).subst σ = tab L (ρ.subst σ.lift) :=
  proof_tab_subst

/-- Renaming commutes with tabulation. -/
theorem tab_ren : {Γ Δ : Ctx S} → (L : S.LTy) → (ρ : Reg S (L.erase :: Γ) K) →
    (r : Ren Γ Δ) → (tab L ρ).ren r = tab L (ρ.ren r.lift) :=
  proof_tab_ren

/-- Weakening commutes with tabulation. -/
theorem tab_wk (L : S.LTy) (ρ : Reg S (L.erase :: Γ) K) {B : S.Ty} :
    (tab L ρ).wk (B := B) = tab L ρ.wk₁ :=
  proof_tab_wk L ρ

/-- Stoup substitution commutes with tabulation: `⌊w. ρ⌋_L[θ/k] ≡ ⌊w. ρ[θ/k]⌋_L`. -/
theorem tab_ssubst : {Γ : Ctx S} → (L : S.LTy) → (ρ : Reg S (L.erase :: Γ) K) →
    (θ : Lbl S Γ K₀ K) → (tab L ρ).ssubst θ = tab L (ρ.ssubst θ.wk) :=
  proof_tab_ssubst

/-- Renaming commutes with `pack`. -/
theorem pack_ren (L : S.LTy) (t : Lbl S Γ K L) (ρ : Ren Γ Δ) :
    (pack L t).ren ρ = pack L (t.ren ρ) := by
  simp only [pack, LTm.ren, dispatch_ren, wk_ren_lift, Tm.ren, Ren.lift]

/-- Substitution of values commutes with `pack`. -/
theorem pack_subst (L : S.LTy) (t : Lbl S Γ K L) (σ : Subst Γ Δ) :
    (pack L t).subst σ = pack L (t.subst σ) := by
  simp only [pack, LTm.subst, dispatch_subst, wk_subst_lift, Tm.subst, Subst.lift, Tm.up]

/-- Stoup substitution commutes with `pack`: `pack(t)[θ/k] ≡ pack(t[θ/k])`. -/
theorem pack_ssubst (L : S.LTy) (t : Lbl S Γ K L) (θ : Lbl S Γ K₀ K) :
    (pack L t).ssubst θ = pack L (t.ssubst θ) := by
  simp only [pack, LTm.ssubst, dispatch_ssubst, wk_ssubst]

/-- Renaming commutes with `unpack`. -/
theorem unpack_ren (L : S.LTy) (t' : Lbl S Γ K (.arr L.erase)) (ρ : Ren Γ Δ) :
    (unpack L t').ren ρ = unpack L (t'.ren ρ) := by
  simp only [unpack, tab_ren, LTm.ren, wk_ren_lift, Tm.ren, Ren.lift]

/-- Substitution of values commutes with `unpack`. -/
theorem unpack_subst (L : S.LTy) (t' : Lbl S Γ K (.arr L.erase)) (σ : Subst Γ Δ) :
    (unpack L t').subst σ = unpack L (t'.subst σ) := by
  simp only [unpack, tab_subst, LTm.subst, wk_subst_lift, Tm.subst, Subst.lift, Tm.up]

/-- Stoup substitution commutes with `unpack`: `unpack(t')[θ/k] ≡ unpack(t'[θ/k])`. -/
theorem unpack_ssubst (L : S.LTy) (t' : Lbl S Γ K (.arr L.erase)) (θ : Lbl S Γ K₀ K) :
    (unpack L t').ssubst θ = unpack L (t'.ssubst θ) := by
  simp only [unpack, tab_ssubst, LTm.ssubst, wk_ssubst]

/-! ## Purity -/

/-- `d_L(v, t)` is pure when `t` is. -/
theorem Pure.dispatch : {Γ : Ctx S} → (L : S.LTy) → (v : Tm S .pure Γ L.erase) →
    {t : Lbl S Γ K L} → t.Pure → (dispatch L v t).Pure :=
  Pure.proof_dispatch

/-- `⌊w. ρ⌋_L` is pure when `ρ` is. -/
theorem Pure.tab : {Γ : Ctx S} → (L : S.LTy) → {ρ : Reg S (L.erase :: Γ) K} → ρ.Pure →
    (tab L ρ).Pure
  | _, .arr _, _, h => .lam h
  | _, .prod L M, _, h => .pair (Pure.tab L (h.subst _)) (Pure.tab M (h.subst _))
  | _, .top, _, _ => .top

/-- `pack_L(t)` is pure when `t` is. -/
theorem Pure.pack (L : S.LTy) {t : Lbl S Γ K L} (h : t.Pure) : (pack L t).Pure :=
  .lam (Pure.dispatch L _ (h.ren _))

/-- `unpack_L(t')` is pure when `t'` is. -/
theorem Pure.unpack (L : S.LTy) {t' : Lbl S Γ K (.arr L.erase)} (h : t'.Pure) :
    (unpack L t').Pure :=
  Pure.tab L (.app _ (h.ren _))

end LTm

/-! ## 2.2(c)–(f): equations -/

namespace LEqv

open LTm

variable {Γ : Ctx S} {K : S.LTy}

/-- 2.2(c), first statement, also varying the tag: if `v = v'` and `t = t'` then
`d_L(v, t) = d_L(v', t')`. -/
theorem dispatch : {Γ : Ctx S} → (L : S.LTy) → {v v' : Tm S .pure Γ L.erase} →
    {t t' : Lbl S Γ K L} → VEqv v v' → LEqv t t' → LEqv (dispatch L v t) (dispatch L v' t') :=
  proof_dispatch

/-- 2.2(c), first statement: if `t = t'` then `d_L(v, t) = d_L(v, t')`. -/
theorem dispatch_congr (L : S.LTy) (v : Tm S .pure Γ L.erase) {t t' : Lbl S Γ K L}
    (h : LEqv t t') : LEqv (LTm.dispatch L v t) (LTm.dispatch L v t') :=
  proof_dispatch_congr L v h

/-- 2.2(c), second statement: if `ρ = ρ'` then `⌊w. ρ⌋_L = ⌊w. ρ'⌋_L`. -/
theorem tab_congr : {Γ : Ctx S} → (L : S.LTy) → {ρ ρ' : Reg S (L.erase :: Γ) K} →
    LEqv ρ ρ' → LEqv (tab L ρ) (tab L ρ') :=
  proof_tab_congr

/-- `pack` respects equality. -/
theorem pack_congr (L : S.LTy) {t t' : Lbl S Γ K L} (h : LEqv t t') :
    LEqv (pack L t) (pack L t') :=
  .lam_congr (dispatch_congr L _ h.wk)

/-- `unpack` respects equality. -/
theorem unpack_congr (L : S.LTy) {t t' : Lbl S Γ K (.arr L.erase)} (h : LEqv t t') :
    LEqv (unpack L t) (unpack L t') :=
  tab_congr L (.app_congr h.wk (.refl _))

/-- 2.2(d): `d_L(v, ⌊w. ρ⌋_L) = ρ[v/w]`. -/
theorem dispatch_tab : {Γ : Ctx S} → (L : S.LTy) → (v : Tm S .pure Γ L.erase) →
    (ρ : Reg S (L.erase :: Γ) K) → LEqv (LTm.dispatch L v (tab L ρ)) (ρ.subst₁ v) :=
  proof_dispatch_tab

/-- Tabulating a case analysis on the tag gives the pair of the tabulated branches:
`⌊w. case w {ιl w₁. ρ₁; ιr w₂. ρ₂}⌋_{L & M} = ⟨⌊w₁. ρ₁⌋_L, ⌊w₂. ρ₂⌋_M⟩`. -/
theorem tab_case (L M : S.LTy) (ρ₁ : Reg S (L.erase :: Γ) K) (ρ₂ : Reg S (M.erase :: Γ) K) :
    LEqv (tab (.prod L M) (.case (.var .z) ρ₁.wk₁ ρ₂.wk₁)) (.pair (tab L ρ₁) (tab M ρ₂)) :=
  proof_tab_case L M ρ₁ ρ₂

/-- 2.2(e): `⌊w. d_L(w, t)⌋_L = t`, where `w` is not free in `t`. -/
theorem tab_dispatch : {Γ : Ctx S} → (L : S.LTy) → (t : Lbl S Γ K L) →
    LEqv (tab L (LTm.dispatch L (.var .z) t.wk)) t :=
  proof_tab_dispatch

/-- 2.2(e) for the stoup variable: `⌊w. d_L(w, k)⌋_L = k`. -/
theorem tab_dispatch_stoup (L : S.LTy) :
    LEqv (tab L (LTm.dispatch L (.var .z) .stoup)) (.stoup : Lbl S Γ L L) :=
  tab_dispatch L .stoup

/-- Tabulating the dispatch into a record of two packed blocks unpacks its components:
`⌊w. d(w, t)⌋_{L & M} = ⟨unpack_L(fst t), unpack_M(snd t)⟩` for `t : (|L| ⇒ R) & (|M| ⇒ R)`, where
`d` is `d_{(|L| ⇒ R) & (|M| ⇒ R)}`.  This is the equation for `θ₁` in the proof of proofs.md 6.8. -/
theorem tab_dispatch_arr (L M : S.LTy) (t : Lbl S Γ K (.prod (.arr L.erase) (.arr M.erase))) :
    LEqv (tab (.prod L M) (LTm.dispatch (.prod (.arr L.erase) (.arr M.erase)) (.var .z) t.wk))
      (.pair (unpack L (.fst t)) (unpack M (.snd t))) :=
  proof_tab_dispatch_arr L M t

/-- 2.2(f), first statement: `unpack_L(pack_L(t)) = t`. -/
theorem unpack_pack (L : S.LTy) (t : Lbl S Γ K L) : LEqv (unpack L (pack L t)) t := by
  refine (tab_congr L ?_).trans (tab_dispatch L t)
  refine (LEqv.arr_beta _ _).trans (.of_eq ?_)
  exact wk₁_subst₁_var _

/-- 2.2(f), second statement: `pack_L(unpack_L(t')) = t'`. -/
theorem pack_unpack (L : S.LTy) (t' : Lbl S Γ K (.arr L.erase)) :
    LEqv (pack L (unpack L t')) t' :=
  proof_pack_unpack L t'

end LEqv

end SSA
