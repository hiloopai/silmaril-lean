module

public import Silmaril.Proofs.SSA.Isotope.LetIter.Regroup.Passive

/-! # Proofs: phase-splitting a bounded chain of phases -/

public section

namespace Silmaril.Isotope.LetIter.LocallyNameless.Regroup

open Silmaril (coprod)

variable {τ : Type} [TypeFormers τ] {ν Φ ε : Type} [DecidableEq ν] [HasTy Φ τ] [HasEff Φ ε] {pe : ε}
  {Γ : Isotope.Ctx ν τ}

local notation "Eq'" => Equiv pe Γ

namespace Chain

omit [DecidableEq ν] [TypeFormers τ] [HasTy Φ τ] in
@[simp] theorem bsubst_batch (c : Chain τ ν Φ) {m k : Nat} (σ : Fin m → Tm ν Φ k) (v : Tm ν Φ m) :
    Tm.bsubst σ (c.batch v) = c.batch (Tm.bsubst σ v) := by
  induction c generalizing m k with
  | last q => simp [batch]
  | cons p M c ih => simp [batch, Tm.bsubst, ih, Tm.upSub]

omit [DecidableEq ν] [TypeFormers τ] [HasTy Φ τ] in
@[simp] theorem rename_batch (c : Chain τ ν Φ) {m k : Nat} (ρ : Fin m → Fin k) (v : Tm ν Φ m) :
    Tm.rename ρ (c.batch v) = c.batch (Tm.rename ρ v) := by
  induction c generalizing m k with
  | last q => simp [batch]
  | cons p M c ih => simp [batch, Tm.rename, ih, Tm.up]

omit [DecidableEq ν] [TypeFormers τ] [HasTy Φ τ] in
theorem pl_batch (c : Chain τ ν Φ) {m : Nat} : pl (.bv 0) (c.batch (.bv 0)) = (c.batch (.bv 0) : Tm ν Φ (m + 1)) := by
  simp [pl, Tm.bsubst]

theorem batch_hasType {B A R : τ} {c : Chain τ ν Φ} (hc : WT Γ B A R c) {m : Nat} {β : BoundCtx τ m}
    {v : Tm ν Φ m} (hv : HasType Φ Γ β v A) : HasType Φ Γ β (c.batch v) (coprod B R) := by
  induction hc generalizing m with
  | last hq => exact pl_hasType hv hq
  | cons hp _ ih => exact .case (pl_hasType hv hp) (.inl .bv) (ih .bv)

theorem inlLast_wt {B A R M : τ} {c : Chain τ ν Φ} (hc : WT Γ B A R c) : WT Γ B A (coprod R M) c.inlLast := by
  induction hc with
  | last hq => exact .last (.case (pl_hasType .bv hq) (.inl .bv) (.inr (.inl .bv)))
  | cons hp _ ih => exact .cons hp ih

omit [DecidableEq ν] [TypeFormers τ] [HasTy Φ τ] in
theorem batch_inlLast_last (q : Tm ν Φ 1) {m : Nat} (v : Tm ν Φ m) :
    (Chain.last (τ := τ) q).inlLast.batch v = Qk q v := by
  simp [inlLast, batch, pl, Tm.bsubst]

/-- Post-composing a batch with `inl` is the batch of `inlLast`. -/
theorem inlLast_batch {B A R M : τ} {c : Chain τ ν Φ} (hc : WT Γ B A R c) {m : Nat} {β : BoundCtx τ m}
    {v : Tm ν Φ m} (hv : HasType Φ Γ β v A) :
    Eq' β (.case (c.batch v) (.inl (.bv 0)) (.inr (.inl (.bv 0)))) (c.inlLast.batch v) (coprod B (coprod R M)) := by
  induction hc generalizing m with
  | @last A R q hq =>
    rw [batch_inlLast_last]
    exact .refl (.case (pl_hasType hv hq) (.inl .bv) (.inr (.inl .bv)))
  | @cons A M' R p c hp hc ih =>
    have he : HasType Φ Γ β (pl v p) (coprod B M') := pl_hasType hv hp
    have hl : HasType Φ Γ (β.snoc B) (.inl (.bv 0)) (coprod B R) := .inl .bv
    have hm : HasType Φ Γ (β.snoc M') (.bv 0) M' := .bv
    have hL : HasType Φ Γ (β.snoc B) (.inl (.bv 0)) (coprod B (coprod R M)) := .inl .bv
    have hR : HasType Φ Γ (β.snoc R) (.inr (.inl (.bv 0))) (coprod B (coprod R M)) := .inr (.inl .bv)
    have e := case_case (pe := pe) he hl (batch_hasType hc hm) hL hR
    simp only [underBinder_inl_bv, underBinder_inr_inl_bv] at e
    refine e.trans (.case (.refl he) ?_ (ih hm))
    have hb : HasType Φ Γ (β.snoc B) (.bv 0) B := .bv
    have hL' : HasType Φ Γ ((β.snoc B).snoc B) (.inl (.bv 0)) (coprod B (coprod R M)) := .inl .bv
    have hR' : HasType Φ Γ ((β.snoc B).snoc (coprod R M)) (.inr (.inl (.bv 0)))
      (coprod B (coprod (coprod R M) M)) := .inr (.inl .bv)
    have e' := case_inl (pe := pe) .bv hb hL' (.inr (.inl (.bv (ι := 0))) :
      HasType Φ Γ ((β.snoc B).snoc R) (.inr (.inl (.bv 0))) (coprod B (coprod R M)))
    simpa [Tm.instantiate, Tm.bsubst] using e'

omit [DecidableEq ν] [TypeFormers τ] [HasTy Φ τ] in
theorem splitWith_last (r q : Tm ν Φ 1) {m : Nat} (v : Tm ν Φ m) :
    splitWith r (Chain.last (τ := τ) q) v = .case v (pl (.bv 0) r) (pl (.bv 0) q) := by
  rw [splitWith]

omit [DecidableEq ν] [TypeFormers τ] [HasTy Φ τ] in
theorem splitWith_cons (r p : Tm ν Φ 1) (M : τ) (c : Chain τ ν Φ) {m : Nat} (v : Tm ν Φ m) :
    splitWith r (.cons p M c) v = splitWith (.case (.bv 0) (Rk r (.bv 0)) (Pk p (.bv 0))) c.inlLast v := by
  rw [splitWith]

/-- **Splitting a chain behind a passive dispatcher**, by induction on the depth. -/
theorem passive {B : τ} : ∀ (n : Nat) (c : Chain τ ν Φ), c.depth = n → ∀ {C A : τ} {r : Tm ν Φ 1},
    HasType Φ Γ ((BoundCtx.nil : BoundCtx τ 0).snoc C) r (coprod B (coprod C A)) →
    WT Γ B A (coprod C A) c → ∀ {m : Nat} {β : BoundCtx τ m} {a : Tm ν Φ m}, HasType Φ Γ β a (coprod C A) →
    Eq' β (.iter a (.case (.bv 0) (pl (.bv 0) r) (c.batch (.bv 0))))
      (.iter (injl c.depth a) (splitWith r c (.bv 0))) B := by
  intro n
  induction n with
  | zero =>
    intro c hd C A r hr hc m β a ha
    cases hc with
    | last hq =>
      rw [splitWith_last]
      exact .refl (.iter ha (.case .bv (pl_hasType .bv hr) (pl_hasType .bv hq)))
    | cons => simp [depth] at hd
  | succ n ih =>
    intro c hd C A r hr hc m β a ha
    cases hc with
    | last => simp [depth] at hd
    | @cons _ M _ p c hp hc =>
      have hd' : c.inlLast.depth = n := by simpa [depth, depth_inlLast] using hd
      have hq : HasType Φ Γ ((BoundCtx.nil : BoundCtx τ 0).snoc M) (c.batch (.bv 0)) (coprod B (coprod C A)) :=
        batch_hasType hc .bv
      have hbody : (.case (.bv 0) (pl (.bv 0) r) ((Chain.cons p M c).batch (.bv 0)) : Tm ν Φ (m + 1)) =
          bodyP r p (c.batch (.bv 0)) (.bv 0) := by
        simp [bodyP, batch, pl_batch]
      rw [hbody]
      have e₁ := regroupP (pe := pe) hr hp hq ha
      -- the split body is the passive body of the extended dispatcher and `inlLast c`
      have hr' : HasType Φ Γ ((BoundCtx.nil : BoundCtx τ 0).snoc (coprod C A))
          (.case (.bv 0) (Rk r (.bv 0)) (Pk p (.bv 0))) (coprod B (coprod (coprod C A) M)) :=
        .case .bv (Rk_hasType hr .bv) (Pk_hasType hp .bv)
      have hy : HasType Φ Γ (β.snoc (coprod (coprod C A) M)) (.bv 0) (coprod (coprod C A) M) := .bv
      have hm : HasType Φ Γ ((β.snoc (coprod (coprod C A) M)).snoc M) (.bv 0) M := .bv
      have hsplit : (splitP r p (c.batch (.bv 0)) (.bv 0) : Tm ν Φ (m + 1)) =
          .case (.bv 0) (pl (.bv 0) (.case (.bv 0) (Rk r (.bv 0)) (Pk p (.bv 0))))
            (.case (c.batch (.bv 0)) (.inl (.bv 0)) (.inr (.inl (.bv 0)))) := by
        simp [splitP, Qk, pl, Tm.bsubst, Tm.upSub, Rk, Pk, Tm.bsubst_comp]
      rw [hsplit] at e₁
      have e₂ : Eq' (β.snoc (coprod (coprod C A) M))
          (.case (.bv 0) (pl (.bv 0) (.case (.bv 0) (Rk r (.bv 0)) (Pk p (.bv 0))))
            (.case (c.batch (.bv 0)) (.inl (.bv 0)) (.inr (.inl (.bv 0)))))
          (.case (.bv 0) (pl (.bv 0) (.case (.bv 0) (Rk r (.bv 0)) (Pk p (.bv 0)))) (c.inlLast.batch (.bv 0)))
          (coprod B (coprod (coprod C A) M)) :=
        .case (.refl hy) (.refl (pl_hasType .bv hr')) (inlLast_batch hc hm)
      have hia : HasType Φ Γ β (.inl a) (coprod (coprod C A) M) := .inl ha
      have e₃ := ih c.inlLast hd' hr' (inlLast_wt hc) hia
      rw [hd'] at e₃
      rw [splitWith_cons, show (Chain.cons p M c).depth = n + 1 by simpa [depth] using hd]
      exact e₁.trans ((Equiv.iter (.refl hia) e₂).trans e₃)

/-- **Phase-splitting a chain.** -/
theorem regroupChain {B S : τ} {c : Chain τ ν Φ} (hc : WT Γ B S S c) {m : Nat} {β : BoundCtx τ m}
    {a : Tm ν Φ m} (ha : HasType Φ Γ β a S) :
    Eq' β (.iter a (c.batch (.bv 0))) (.iter (c.entry a) (c.split (.bv 0))) B := by
  cases hc with
  | last hq => exact .refl (.iter ha (pl_hasType .bv hq))
  | @cons _ M _ p c hp hc =>
    have hq : HasType Φ Γ ((BoundCtx.nil : BoundCtx τ 0).snoc M) (c.batch (.bv 0)) (coprod B S) :=
      batch_hasType hc .bv
    have hbody : ((Chain.cons p M c).batch (.bv 0) : Tm ν Φ (m + 1)) = body2 p (c.batch (.bv 0)) (.bv 0) := by
      simp [body2, batch, pl_batch]
    rw [hbody]
    have e₁ := regroup (pe := pe) hp hq ha
    have hr : HasType Φ Γ ((BoundCtx.nil : BoundCtx τ 0).snoc S) (Pk p (.bv 0)) (coprod B (coprod S M)) :=
      .case (pl_hasType .bv hp) (.inl .bv) (.inr (.inr .bv))
    have hy : HasType Φ Γ (β.snoc (coprod S M)) (.bv 0) (coprod S M) := .bv
    have hm : HasType Φ Γ ((β.snoc (coprod S M)).snoc M) (.bv 0) M := .bv
    have hsplit : (body1 p (c.batch (.bv 0)) (.bv 0) : Tm ν Φ (m + 1)) =
        .case (.bv 0) (pl (.bv 0) (Pk p (.bv 0)))
          (.case (c.batch (.bv 0)) (.inl (.bv 0)) (.inr (.inl (.bv 0)))) := by
      simp [body1, C1, Dt, Pk, pl, Tm.bsubst, Tm.upSub, Tm.bsubst_comp]
    rw [hsplit] at e₁
    have e₂ : Eq' (β.snoc (coprod S M))
        (.case (.bv 0) (pl (.bv 0) (Pk p (.bv 0))) (.case (c.batch (.bv 0)) (.inl (.bv 0)) (.inr (.inl (.bv 0)))))
        (.case (.bv 0) (pl (.bv 0) (Pk p (.bv 0))) (c.inlLast.batch (.bv 0))) (coprod B (coprod S M)) :=
      .case (.refl hy) (.refl (pl_hasType .bv hr)) (inlLast_batch hc hm)
    have hia : HasType Φ Γ β (.inl a) (coprod S M) := .inl ha
    have e₃ := passive (pe := pe) _ c.inlLast rfl hr (inlLast_wt hc) hia
    rw [depth_inlLast] at e₃
    exact e₁.trans ((Equiv.iter (.refl hia) e₂).trans e₃)


theorem injl_hasType {m : Nat} {β : BoundCtx τ m} {X : τ} (c : Chain τ ν Φ) {a : Tm ν Φ m}
    (ha : HasType Φ Γ β a X) : HasType Φ Γ β (injl c.depth a) (c.state X) := by
  induction c generalizing X a with
  | last q => exact ha
  | cons p M c ih => exact ih (.inl ha)

theorem entry_hasType_proof {B S : τ} {c : Chain τ ν Φ} (_hc : WT Γ B S S c) {m : Nat} {β : BoundCtx τ m}
    {a : Tm ν Φ m} (ha : HasType Φ Γ β a S) : HasType Φ Γ β (c.entry a) (c.splitState S) := by
  cases c with
  | last q => exact ha
  | cons p M c => exact injl_hasType c (.inl ha)

end Chain

end Silmaril.Isotope.LetIter.LocallyNameless.Regroup
