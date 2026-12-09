module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Norm.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Packet
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Syntax

/-! # Proofs: retractions onto finite enumerations -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure)
open LetIter.LocallyNameless.Regroup (pl pl_hasType bsubst_pl rename_pl case_case case_inl case_inr)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "emb" => Morphism.CaseIter.embed

section Subst

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_pl {m : Nat} (X : ITm Empty Φ m) (Y Z : ITm Empty Φ 1) : pl X (pl Y Z) = pl (pl X Y) Z := by
  show ITm.bsubst (fun _ => X) (pl Y Z) = _
  rw [bsubst_pl]
  rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_bv {m : Nat} (X : ITm Empty Φ m) : pl X (.bv 0 : ITm Empty Φ 1) = X := rfl

/-- **A pure binding is a substitution.** -/
theorem let_pl {m : Nat} {β : BoundCtx (Ty α) m} {B T : Ty α} {X : ITm Empty Φ m} {D : ITm Empty Φ 1}
    (hp : Pure pe X) (hX : HasType Φ Γ₀ β X B) (hD : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc B) D T) :
    Equiv pe Γ₀ β (.let₁ X (pl (.bv 0) D)) (pl X D) T := by
  have e := Equiv.letBeta (pureEff := pe) hp hX (pl_hasType (.bv (ι := 0) : HasType Φ Γ₀ (β.snoc B) (.bv 0) B) hD)
  rwa [show ITm.instantiate (pl (.bv 0 : ITm Empty Φ (m + 1)) D) X = pl X D by
    simp only [ITm.instantiate, bsubst_pl]; rfl] at e

theorem pl_congr_arg {m : Nat} {β : BoundCtx (Ty α) m} {B T : Ty α} {X X' : ITm Empty Φ m} {D : ITm Empty Φ 1}
    (hp : Pure pe X) (hp' : Pure pe X') (h : Equiv pe Γ₀ β X X' B)
    (hD : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc B) D T) :
    Equiv pe Γ₀ β (pl X D) (pl X' D) T :=
  (let_pl hp h.hasType.1 hD).symm.trans ((Equiv.let₁ h (.refl (pl_hasType (.bv (ι := 0) :
    HasType Φ Γ₀ (β.snoc B) (.bv 0) B) hD))).trans
    (let_pl hp' h.hasType.2 hD))

theorem pl_congr_body {m : Nat} {β : BoundCtx (Ty α) m} {B T : Ty α} {X : ITm Empty Φ m} {D D' : ITm Empty Φ 1}
    (hp : Pure pe X) (hX : HasType Φ Γ₀ β X B)
    (h : Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc B) D D' T) :
    Equiv pe Γ₀ β (pl X D) (pl X D') T :=
  (let_pl hp hX h.hasType.1).symm.trans ((Equiv.let₁ (.refl hX) (equiv_pl h)).trans (let_pl hp hX h.hasType.2))

theorem pure_pl {m : Nat} {X : ITm Empty Φ m} {D : ITm Empty Φ 1} (hX : Pure pe X) (hD : Pure pe D) :
    Pure pe (pl X D) :=
  hD.bsubst (fun _ => hX)

omit [HasEff Φ ε] in
theorem emb_typed {m : Nat} {β : BoundCtx (Ty α) m} {t : LTm m} {A : Ty α}
    (d : LetCase.LocallyNameless.Derivation Φ Γ₀ β t A) : HasType Φ Γ₀ β (emb t) A :=
  Morphism.CaseIter.embed_hasType d.toHasType

omit [HasEff Φ ε] in
theorem pl0_hasType {m : Nat} {δ : BoundCtx (Ty α) m} {A T : Ty α} {t : ITm Empty Φ 1}
    (ht : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) t T) :
    HasType Φ Γ₀ (δ.snoc A) (pl (.bv 0) t) T :=
  pl_hasType (.bv (ι := 0) : HasType Φ Γ₀ (δ.snoc A) (.bv 0) A) ht

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem emb_let_atTop (e d : LTm 1) : emb (.let₁ e (atTop d)) = .let₁ (emb e) (pl (.bv 0) (emb d)) := by
  rw [← embed_atTop]
  rfl

end Subst

variable {A B C : Ty α}

/-- The retraction, as a substitution. -/
theorem Retract.plRet (r : Retract Φ pe A B) :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) (pl (emb r.enc) (emb r.dec)) (.bv 0) A := by
  have h := r.ret
  rw [emb_let_atTop] at h
  exact (let_pl (pure_embed _ r.encF) (emb_typed r.encD) (emb_typed r.decD)).symm.trans h

/-- A retraction from its substitution form. -/
theorem ret_of_pl {enc dec : LTm 1}
    (encD : LetCase.LocallyNameless.Derivation Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) enc B)
    (decD : LetCase.LocallyNameless.Derivation Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc B) dec A)
    (encF : opFree enc = true)
    (h : Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) (pl (emb enc) (emb dec)) (.bv 0) A) :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) (emb (.let₁ enc (atTop dec))) (.bv 0) A := by
  rw [emb_let_atTop]
  exact (let_pl (pure_embed _ encF) (emb_typed encD) (emb_typed decD)).trans h

/-- The identity retraction. -/
def Retract.refl (A : Ty α) : Retract Φ pe A A where
  enc := .bv 0
  dec := .bv 0
  encD := .bv
  decD := .bv
  encF := rfl
  decF := rfl
  ret := Equiv.letEta .bv

/-- **Retractions compose.** -/
def Retract.trans (r₁ : Retract Φ pe A B) (r₂ : Retract Φ pe B C) : Retract Φ pe A C where
  enc := .let₁ r₁.enc (atTop r₂.enc)
  dec := .let₁ r₂.dec (atTop r₁.dec)
  encD := .let₁ r₁.encD (r₂.encD.bsubst (topDS B _))
  decD := .let₁ r₂.decD (r₁.decD.bsubst (topDS B _))
  encF := by simp [opFree, r₁.encF, opFree_atTop _ r₂.encF]
  decF := by simp [opFree, r₂.decF, opFree_atTop _ r₁.decF]
  ret := by
    have encD : LetCase.LocallyNameless.Derivation Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A)
        (.let₁ r₁.enc (atTop r₂.enc)) C := .let₁ r₁.encD (r₂.encD.bsubst (topDS B _))
    have decD : LetCase.LocallyNameless.Derivation Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc C)
        (.let₁ r₂.dec (atTop r₁.dec)) A := .let₁ r₂.decD (r₁.decD.bsubst (topDS B _))
    have encF : opFree (.let₁ r₁.enc (atTop r₂.enc) : LTm 1) = true := by
      simp [opFree, r₁.encF, opFree_atTop _ r₂.encF]
    refine ret_of_pl encD decD encF ?_
    have p₁ := pure_embed (pe := pe) _ r₁.encF
    have p₂ := pure_embed (pe := pe) _ r₂.encF
    have t₁ := emb_typed r₁.encD
    have t₂ := emb_typed r₂.encD
    have u₁ := emb_typed r₁.decD
    have u₂ := emb_typed r₂.decD
    -- `enc ≡ e₂ ∘ e₁` and `dec ≡ d₁ ∘ d₂`, as substitutions
    have hE : Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) (emb (.let₁ r₁.enc (atTop r₂.enc)))
        (pl (emb r₁.enc) (emb r₂.enc)) C := by
      rw [emb_let_atTop]; exact let_pl p₁ t₁ t₂
    have hD : Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc C) (emb (.let₁ r₂.dec (atTop r₁.dec)))
        (pl (emb r₂.dec) (emb r₁.dec)) A := by
      rw [emb_let_atTop]; exact let_pl (pure_embed _ r₂.decF) u₂ u₁
    have q₁₂ : Pure pe (pl (emb r₁.enc) (emb r₂.enc)) := pure_pl p₁ p₂
    have s₁ := pl_congr_arg (pe := pe) (pure_embed _ encF) q₁₂ hE (emb_typed decD)
    have s₂ := pl_congr_body (pe := pe) q₁₂ (pl_hasType t₁ t₂) hD
    rw [pl_pl (pl (emb r₁.enc) (emb r₂.enc)) (emb r₂.dec) (emb r₁.dec)] at s₂
    -- `d₂ ∘ e₂ ≡ id` under `e₁`
    have s₃ := pl_congr_body (pe := pe) p₁ t₁ r₂.plRet
    rw [pl_pl, pl_bv] at s₃
    have s₄ := pl_congr_arg (pe := pe) (pure_pl q₁₂ (pure_embed _ r₂.decF)) p₁ s₃ u₁
    exact s₁.trans (s₂.trans (s₄.trans r₁.plRet))

section Unit

variable (X : Ty α)

theorem unitL_ret :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.product .unit X))
      (pl (emb (.let₂ (.bv 0) (.bv 0) : LTm 1)) (emb (.pair .unit (.bv 0) : LTm 1))) (.bv 0) (.product .unit X) := by
  show Equiv pe Γ₀ _ (.pair .unit (.let₂ (.bv 0) (.bv 0))) (.bv 0) _
  have hp : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.product .unit X)) (.bv 0 : ITm Empty Φ 1)
      (.product .unit X) := .bv
  have hL : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.product .unit X))
      (.let₂ (.bv 0) (.bv 0) : ITm Empty Φ 1) X := .let₂ hp .bv
  have pL : Pure pe (.let₂ (.bv 0) (.bv 0) : ITm Empty Φ 1) := .let₂ .bv .bv
  have hD : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc X) (.pair .unit (.bv 0) : ITm Empty Φ 1)
      (.product .unit X) := .pair .unit .bv
  have a := (let_pl (pe := pe) pL hL hD).symm
  have b := Equiv.bindLetPair (pureEff := pe) hp
    (.bv : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.product .unit X)).snoc .unit |>.snoc X)
      (.bv 0 : ITm Empty Φ 3) X)
    (.pair .unit .bv : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.product .unit X)).snoc X)
      (.pair .unit (.bv 0) : ITm Empty Φ 2) (.product .unit X))
  have hc : HasType Φ Γ₀ ((((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.product .unit X)).snoc .unit |>.snoc X).snoc X)
      (.pair .unit (.bv 0) : ITm Empty Φ 4) (.product .unit X) := .pair .unit .bv
  have c := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 0 : ITm Empty Φ 3))
    (.bv : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.product .unit X)).snoc .unit |>.snoc X)
      (.bv 0 : ITm Empty Φ 3) X) hc
  have d : Equiv pe Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.product .unit X)).snoc .unit |>.snoc X)
      (.pair .unit (.bv 0) : ITm Empty Φ 3) (.pair (.bv 1) (.bv 0)) (.product .unit X) :=
    .pair (unit_eq_bv (i := 1) rfl) (.refl .bv)
  exact a.trans (b.trans ((Equiv.let₂ (.refl hp) (c.trans d)).trans (Equiv.pairEta hp)))

/-- **`unit × X` retracts onto `X`.** -/
def Retract.unitL : Retract Φ pe (.product .unit X) X where
  enc := .let₂ (.bv 0) (.bv 0)
  dec := .pair .unit (.bv 0)
  encD := .let₂ .bv .bv
  decD := .pair .unit .bv
  encF := rfl
  decF := rfl
  ret := ret_of_pl (.let₂ .bv .bv) (.pair .unit .bv) rfl (unitL_ret X)

end Unit

section Sum

variable {A' B' : Ty α}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem underBinder_inl_pl {m : Nat} (K : ITm Empty Φ 1) :
    ITm.underBinder (.inl (pl (.bv 0 : ITm Empty Φ (m + 1)) K)) = .inl (pl (.bv 0) K) := by
  show ITm.inl (ITm.underBinder _) = _
  rw [underBinder_pl]

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem underBinder_inr_pl {m : Nat} (K : ITm Empty Φ 1) :
    ITm.underBinder (.inr (pl (.bv 0 : ITm Empty Φ (m + 1)) K)) = .inr (pl (.bv 0) K) := by
  show ITm.inr (ITm.underBinder _) = _
  rw [underBinder_pl]

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem inst_inl_pl {m : Nat} (X : ITm Empty Φ m) (K : ITm Empty Φ 1) :
    ITm.instantiate (.inl (pl (.bv 0 : ITm Empty Φ (m + 1)) K)) X = .inl (pl X K) := by
  simp only [ITm.instantiate, ITm.bsubst, bsubst_pl]
  rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem inst_inr_pl {m : Nat} (X : ITm Empty Φ m) (K : ITm Empty Φ 1) :
    ITm.instantiate (.inr (pl (.bv 0 : ITm Empty Φ (m + 1)) K)) X = .inr (pl X K) := by
  simp only [ITm.instantiate, ITm.bsubst, bsubst_pl]
  rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_case_inl_inr (X : ITm Empty Φ 1) (K L : ITm Empty Φ 1) :
    pl X (.case (.bv 0) (.inl (pl (.bv 0) K)) (.inr (pl (.bv 0) L))) =
      .case X (.inl (pl (.bv 0) K)) (.inr (pl (.bv 0) L)) := by
  show ITm.bsubst (fun _ => X) _ = _
  simp only [ITm.bsubst, bsubst_pl]
  rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem emb_case_atTop (e f : LTm 1) :
    emb (.case (.bv 0) (.inl (atTop e)) (.inr (atTop f)) : LTm 1) =
      .case (.bv 0) (.inl (pl (.bv 0) (emb e))) (.inr (pl (.bv 0) (emb f))) := by
  show ITm.case _ (.inl (emb (atTop e))) (.inr (emb (atTop f))) = _
  rw [embed_atTop, embed_atTop]
  rfl

theorem sumC_ret (r₁ : Retract Φ pe A A') (r₂ : Retract Φ pe B B') :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.coprod A B))
      (pl (emb (.case (.bv 0) (.inl (atTop r₁.enc)) (.inr (atTop r₂.enc)) : LTm 1))
        (emb (.case (.bv 0) (.inl (atTop r₁.dec)) (.inr (atTop r₂.dec)) : LTm 1))) (.bv 0) (.coprod A B) := by
  rw [emb_case_atTop, emb_case_atTop, pl_case_inl_inr]
  have he : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.coprod A B)) (.bv 0 : ITm Empty Φ 1)
      (.coprod A B) := .bv
  have hl : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.coprod A B)).snoc A)
      (.inl (pl (.bv 0) (emb r₁.enc)) : ITm Empty Φ 2) (.coprod A' B') := .inl (pl0_hasType (emb_typed r₁.encD))
  have hr : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.coprod A B)).snoc B)
      (.inr (pl (.bv 0) (emb r₂.enc)) : ITm Empty Φ 2) (.coprod A' B') := .inr (pl0_hasType (emb_typed r₂.encD))
  have hL : ∀ {m : Nat} {δ : BoundCtx (Ty α) m}, HasType Φ Γ₀ (δ.snoc A')
      (.inl (pl (.bv 0) (emb r₁.dec)) : ITm Empty Φ (m + 1)) (.coprod A B) :=
    .inl (pl0_hasType (emb_typed r₁.decD))
  have hR : ∀ {m : Nat} {δ : BoundCtx (Ty α) m}, HasType Φ Γ₀ (δ.snoc B')
      (.inr (pl (.bv 0) (emb r₂.dec)) : ITm Empty Φ (m + 1)) (.coprod A B) :=
    .inr (pl0_hasType (emb_typed r₂.decD))
  have c₁ := case_case (pe := pe) he hl hr hL hR
  rw [underBinder_inl_pl, underBinder_inr_pl] at c₁
  have p₁ : Pure pe (pl (.bv 0 : ITm Empty Φ 2) (emb r₁.enc)) := pure_pl .bv (pure_embed _ r₁.encF)
  have p₂ : Pure pe (pl (.bv 0 : ITm Empty Φ 2) (emb r₂.enc)) := pure_pl .bv (pure_embed _ r₂.encF)
  have bl := case_inl (pe := pe) (B := B') (β := ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.coprod A B)).snoc A) p₁
    (pl0_hasType (emb_typed r₁.encD)) hL hR
  rw [inst_inl_pl, ← pl_pl] at bl
  have br := case_inr (pe := pe) (A := A') (β := ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.coprod A B)).snoc B) p₂
    (pl0_hasType (emb_typed r₂.encD)) hL hR
  rw [inst_inr_pl, ← pl_pl] at br
  have kl := equiv_pl (δ := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.coprod A B)) r₁.plRet
  have kr := equiv_pl (δ := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.coprod A B)) r₂.plRet
  rw [pl_bv] at kl kr
  exact c₁.trans ((Equiv.case (.refl he) (bl.trans (.inl kl)) (br.trans (.inr kr))).trans (Equiv.caseEta he))

/-- **Retractions on both summands.** -/
def Retract.sumC (r₁ : Retract Φ pe A A') (r₂ : Retract Φ pe B B') : Retract Φ pe (.coprod A B) (.coprod A' B') where
  enc := .case (.bv 0) (.inl (atTop r₁.enc)) (.inr (atTop r₂.enc))
  dec := .case (.bv 0) (.inl (atTop r₁.dec)) (.inr (atTop r₂.dec))
  encD := .case .bv (.inl (r₁.encD.bsubst (topDS A _))) (.inr (r₂.encD.bsubst (topDS B _)))
  decD := .case .bv (.inl (r₁.decD.bsubst (topDS A' _))) (.inr (r₂.decD.bsubst (topDS B' _)))
  encF := by simp [opFree, opFree_atTop _ r₁.encF, opFree_atTop _ r₂.encF]
  decF := by simp [opFree, opFree_atTop _ r₁.decF, opFree_atTop _ r₂.decF]
  ret := ret_of_pl (.case .bv (.inl (r₁.encD.bsubst (topDS A _))) (.inr (r₂.encD.bsubst (topDS B _))))
    (.case .bv (.inl (r₁.decD.bsubst (topDS A' _))) (.inr (r₂.decD.bsubst (topDS B' _))))
    (by simp [opFree, opFree_atTop _ r₁.encF, opFree_atTop _ r₂.encF]) (sumC_ret r₁ r₂)

end Sum

section Prod

variable {X X' : Ty α} (Cc : Ty α)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem emb_let2_pair_atTop (e : LTm 1) :
    emb (.let₂ (.bv 0) (.pair (.bv 1) (atTop e)) : LTm 1) =
      .let₂ (.bv 0) (.pair (.bv 1) (pl (.bv 0) (emb e))) := by
  show ITm.let₂ _ (.pair _ (emb (atTop e))) = _
  rw [embed_atTop]
  rfl

theorem prodR_ret (r : Retract Φ pe X X') :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.product Cc X))
      (emb (.let₁ (.let₂ (.bv 0) (.pair (.bv 1) (atTop r.enc))) (atTop (.let₂ (.bv 0) (.pair (.bv 1) (atTop r.dec)))) :
        LTm 1)) (.bv 0) (.product Cc X) := by
  rw [emb_let_atTop, emb_let2_pair_atTop, emb_let2_pair_atTop]
  have hpl : pl (.bv 0 : ITm Empty Φ 2) (.let₂ (.bv 0) (.pair (.bv 1) (pl (.bv 0) (emb r.dec)))) =
      .let₂ (.bv 0) (.pair (.bv 1) (pl (.bv 0) (emb r.dec))) := by
    show ITm.bsubst _ _ = _
    simp only [ITm.bsubst, bsubst_pl]
    rfl
  rw [hpl]
  -- contexts
  have hp : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.product Cc X)) (.bv 0 : ITm Empty Φ 1)
      (.product Cc X) := .bv
  have hM : HasType Φ Γ₀ ((((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.product Cc X)).snoc Cc).snoc X)
      (.pair (.bv 1) (pl (.bv 0) (emb r.enc)) : ITm Empty Φ 3) (.product Cc X') :=
    .pair .bv (pl0_hasType (emb_typed r.encD))
  have hK : ∀ {m : Nat} {δ : BoundCtx (Ty α) m}, HasType Φ Γ₀ ((δ.snoc Cc).snoc X')
      (.pair (.bv 1) (pl (.bv 0) (emb r.dec)) : ITm Empty Φ (m + 2)) (.product Cc X) :=
    .pair .bv (pl0_hasType (emb_typed r.decD))
  have hd : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.product Cc X)).snoc (.product Cc X'))
      (.let₂ (.bv 0) (.pair (.bv 1) (pl (.bv 0) (emb r.dec))) : ITm Empty Φ 2) (.product Cc X) :=
    .let₂ .bv hK
  have s₂ := Equiv.bindLetPair (pureEff := pe) hp hM hd
  have hu : ITm.underBinder (ITm.underBinder
      (.let₂ (.bv 0) (.pair (.bv 1) (pl (.bv 0) (emb r.dec))) : ITm Empty Φ 2)) =
      .let₂ (.bv 0) (.pair (.bv 1) (pl (.bv 0) (emb r.dec))) := by
    simp only [ITm.underBinder, ITm.rename, rename_pl]
    rfl
  rw [hu] at s₂
  have pM : Pure pe (.pair (.bv 1) (pl (.bv 0) (emb r.enc)) : ITm Empty Φ 3) :=
    .pair .bv (pure_pl .bv (pure_embed _ r.encF))
  have s₃ := Equiv.letBeta (pureEff := pe) pM hM
    (.let₂ .bv hK : HasType Φ Γ₀ (((((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.product Cc X)).snoc Cc).snoc X).snoc
      (.product Cc X')) (.let₂ (.bv 0) (.pair (.bv 1) (pl (.bv 0) (emb r.dec))) : ITm Empty Φ 4) (.product Cc X))
  have hi : ITm.instantiate (.let₂ (.bv 0) (.pair (.bv 1) (pl (.bv 0) (emb r.dec))) : ITm Empty Φ 4)
      (.pair (.bv 1) (pl (.bv 0) (emb r.enc))) =
      .let₂ (.pair (.bv 1) (pl (.bv 0) (emb r.enc))) (.pair (.bv 1) (pl (.bv 0) (emb r.dec))) := by
    simp only [ITm.instantiate, ITm.bsubst, bsubst_pl]
    rfl
  rw [hi] at s₃
  have hC : HasType Φ Γ₀ ((((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.product Cc X)).snoc Cc).snoc X)
      (.bv 1 : ITm Empty Φ 3) Cc := .bv
  have hE : HasType Φ Γ₀ ((((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.product Cc X)).snoc Cc).snoc X)
      (pl (.bv 0) (emb r.enc) : ITm Empty Φ 3) X' := pl0_hasType (emb_typed r.encD)
  have s₄ := Equiv.pairBeta (pureEff := pe) hC hE hK
  have s₅ := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 1 : ITm Empty Φ 3)) hC
    (.let₁ hE.lift hK)
  have hK₂ : HasType Φ Γ₀ (((((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.product Cc X)).snoc Cc).snoc X).snoc X')
      (.pair (.bv 2) (pl (.bv 0) (emb r.dec)) : ITm Empty Φ 4) (.product Cc X) :=
    .pair .bv (pl0_hasType (emb_typed r.decD))
  have s₆ := Equiv.letBeta (pureEff := pe) (pure_pl .bv (pure_embed _ r.encF)) hE hK₂
  have hi₅ : ITm.instantiate (.let₁ (ITm.lift (pl (.bv 0) (emb r.enc))) (.pair (.bv 1) (pl (.bv 0) (emb r.dec))) :
      ITm Empty Φ 4) (.bv 1) = .let₁ (pl (.bv 0) (emb r.enc)) (.pair (.bv 2) (pl (.bv 0) (emb r.dec))) := by
    simp only [ITm.instantiate, ITm.bsubst, ITm.lift, bsubst_pl, rename_pl]
    rfl
  rw [hi₅] at s₅
  have hi₆ : ITm.instantiate (.pair (.bv 2) (pl (.bv 0) (emb r.dec)) : ITm Empty Φ 4) (pl (.bv 0) (emb r.enc)) =
      .pair (.bv 1) (pl (pl (.bv 0) (emb r.enc)) (emb r.dec)) := by
    simp only [ITm.instantiate, ITm.bsubst, bsubst_pl]
    rfl
  rw [hi₆] at s₆
  have k := equiv_pl (δ := ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.product Cc X)).snoc Cc) r.plRet
  rw [pl_bv, pl_pl] at k
  have s₇ : Equiv pe Γ₀ ((((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.product Cc X)).snoc Cc).snoc X)
      (.pair (.bv 1) (pl (pl (.bv 0) (emb r.enc)) (emb r.dec)) : ITm Empty Φ 3) (.pair (.bv 1) (.bv 0))
      (.product Cc X) := .pair (.refl hC) k
  exact s₂.trans ((Equiv.let₂ (.refl hp) (s₃.trans (s₄.trans (s₅.trans (s₆.trans s₇))))).trans
    (Equiv.pairEta hp))

/-- **A retraction on the right factor of a product.** -/
def Retract.prodR (r : Retract Φ pe X X') : Retract Φ pe (.product Cc X) (.product Cc X') where
  enc := .let₂ (.bv 0) (.pair (.bv 1) (atTop r.enc))
  dec := .let₂ (.bv 0) (.pair (.bv 1) (atTop r.dec))
  encD := .let₂ .bv (.pair .bv (r.encD.bsubst (topDS X _)))
  decD := .let₂ .bv (.pair .bv (r.decD.bsubst (topDS X' _)))
  encF := by simp [opFree, opFree_atTop _ r.encF]
  decF := by simp [opFree, opFree_atTop _ r.decF]
  ret := prodR_ret Cc r

end Prod

section Distrib

variable (A B Cc : Ty α)

/-- `(a, c) ↦ case a { a₁ ⇒ inl (a₁, c) } { a₂ ⇒ inr (a₂, c) }`. -/
def distEnc : LTm 1 := .let₂ (.bv 0) (.case (.bv 1) (.inl (.pair (.bv 0) (.bv 1))) (.inr (.pair (.bv 0) (.bv 1))))

/-- `s ↦ case s { (a₁, c) ⇒ (inl a₁, c) } { (a₂, c) ⇒ (inr a₂, c) }`. -/
def distDec : LTm 1 := .case (.bv 0) (.let₂ (.bv 0) (.pair (.inl (.bv 1)) (.bv 0)))
  (.let₂ (.bv 0) (.pair (.inr (.bv 1)) (.bv 0)))

/-- The distributed types and the context after unpacking. -/
abbrev dP : Ty α := .product (.coprod A B) Cc
abbrev dS : Ty α := .coprod (.product A Cc) (.product B Cc)
abbrev dctx : BoundCtx (Ty α) 3 := (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (dP A B Cc)).snoc (.coprod A B)).snoc Cc

theorem distrib_ret :
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (dP A B Cc))
      (emb (.let₁ (distEnc (Φ := Φ)) (atTop distDec))) (.bv 0) (dP A B Cc) := by
  show Equiv pe Γ₀ _ (.let₁ (.let₂ (.bv 0) (.case (.bv 1) (.inl (.pair (.bv 0) (.bv 1))) (.inr (.pair (.bv 0) (.bv 1)))))
    (.case (.bv 0) (.let₂ (.bv 0) (.pair (.inl (.bv 1)) (.bv 0))) (.let₂ (.bv 0) (.pair (.inr (.bv 1)) (.bv 0)))))
    (.bv 0) (dP A B Cc)
  -- the decoder, typed at any depth
  have hD : ∀ {m : Nat} {δ : BoundCtx (Ty α) m}, HasType Φ Γ₀ (δ.snoc (dS A B Cc))
      (.case (.bv 0) (.let₂ (.bv 0) (.pair (.inl (.bv 1)) (.bv 0))) (.let₂ (.bv 0) (.pair (.inr (.bv 1)) (.bv 0))) :
        ITm Empty Φ (m + 1)) (dP A B Cc) :=
    .case .bv (.let₂ .bv (.pair (.inl .bv) .bv)) (.let₂ .bv (.pair (.inr .bv) .bv))
  have hp : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (dP A B Cc)) (.bv 0 : ITm Empty Φ 1) (dP A B Cc) := .bv
  have hcase : HasType Φ Γ₀ (dctx A B Cc)
      (.case (.bv 1) (.inl (.pair (.bv 0) (.bv 1))) (.inr (.pair (.bv 0) (.bv 1))) : ITm Empty Φ 3) (dS A B Cc) :=
    .case .bv (.inl (.pair .bv .bv)) (.inr (.pair .bv .bv))
  -- (1) the pair binding commutes outwards
  have s₁ := Equiv.bindLetPair (pureEff := pe) hp hcase hD
  -- (2) the case binding commutes outwards
  have s₂ := Equiv.bindLetCase (pureEff := pe)
    (.bv : HasType Φ Γ₀ (dctx A B Cc) (.bv 1 : ITm Empty Φ 3) (.coprod A B))
    (.inl (.pair .bv .bv) : HasType Φ Γ₀ ((dctx A B Cc).snoc A) (.inl (.pair (.bv 0) (.bv 1)) : ITm Empty Φ 4) (dS A B Cc))
    (.inr (.pair .bv .bv) : HasType Φ Γ₀ ((dctx A B Cc).snoc B) (.inr (.pair (.bv 0) (.bv 1)) : ITm Empty Φ 4) (dS A B Cc)) hD
  -- (3) each arm reduces to a pair
  have armL : Equiv pe Γ₀ ((dctx A B Cc).snoc A)
      (.let₁ (.inl (.pair (.bv 0) (.bv 1))) (.case (.bv 0) (.let₂ (.bv 0) (.pair (.inl (.bv 1)) (.bv 0))) (.let₂ (.bv 0) (.pair (.inr (.bv 1)) (.bv 0)))) : ITm Empty Φ 4)
      (.pair (.inl (.bv 0)) (.bv 1)) (dP A B Cc) := by
    have hv : HasType Φ Γ₀ ((dctx A B Cc).snoc A) (.pair (.bv 0) (.bv 1) : ITm Empty Φ 4) (.product A Cc) := .pair .bv .bv
    have pv : Pure pe (.pair (.bv 0) (.bv 1) : ITm Empty Φ 4) := .pair .bv .bv
    have a₁ := Equiv.letBeta (pureEff := pe) (.inl pv) (.inl hv : HasType Φ Γ₀ ((dctx A B Cc).snoc A) (.inl (.pair (.bv 0) (.bv 1)) : ITm Empty Φ 4) (dS A B Cc)) (hD (δ := (dctx A B Cc).snoc A))
    have a₂ := case_inl (pe := pe) pv hv (.let₂ .bv (.pair (.inl .bv) .bv) :
      HasType Φ Γ₀ (((dctx A B Cc).snoc A).snoc (.product A Cc)) (.let₂ (.bv 0) (.pair (.inl (.bv 1)) (.bv 0))) (dP A B Cc))
      (.let₂ .bv (.pair (.inr .bv) .bv) :
        HasType Φ Γ₀ (((dctx A B Cc).snoc A).snoc (.product B Cc)) (.let₂ (.bv 0) (.pair (.inr (.bv 1)) (.bv 0))) (dP A B Cc))
    have a₃ := Equiv.pairBeta (pureEff := pe)
      (.bv : HasType Φ Γ₀ ((dctx A B Cc).snoc A) (.bv 0 : ITm Empty Φ 4) A) (.bv : HasType Φ Γ₀ ((dctx A B Cc).snoc A) (.bv 1) Cc)
      (.pair (.inl .bv) .bv : HasType Φ Γ₀ ((((dctx A B Cc).snoc A).snoc A).snoc Cc) (.pair (.inl (.bv 1)) (.bv 0)) (dP A B Cc))
    have a₄ := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 0 : ITm Empty Φ 4))
      (.bv : HasType Φ Γ₀ ((dctx A B Cc).snoc A) (.bv 0 : ITm Empty Φ 4) A)
      (.let₁ (.bv : HasType Φ Γ₀ (((dctx A B Cc).snoc A).snoc A) (.bv 2 : ITm Empty Φ 5) Cc)
        (.pair (.inl .bv) .bv : HasType Φ Γ₀ ((((dctx A B Cc).snoc A).snoc A).snoc Cc) (.pair (.inl (.bv 1)) (.bv 0)) (dP A B Cc)))
    have a₅ := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 1 : ITm Empty Φ 4))
      (.bv : HasType Φ Γ₀ ((dctx A B Cc).snoc A) (.bv 1 : ITm Empty Φ 4) Cc)
      (.pair (.inl .bv) .bv : HasType Φ Γ₀ (((dctx A B Cc).snoc A).snoc Cc) (.pair (.inl (.bv 1)) (.bv 0) : ITm Empty Φ 5) (dP A B Cc))
    exact a₁.trans (a₂.trans (a₃.trans (a₄.trans a₅)))
  have armR : Equiv pe Γ₀ ((dctx A B Cc).snoc B)
      (.let₁ (.inr (.pair (.bv 0) (.bv 1))) (.case (.bv 0) (.let₂ (.bv 0) (.pair (.inl (.bv 1)) (.bv 0))) (.let₂ (.bv 0) (.pair (.inr (.bv 1)) (.bv 0)))) : ITm Empty Φ 4)
      (.pair (.inr (.bv 0)) (.bv 1)) (dP A B Cc) := by
    have hv : HasType Φ Γ₀ ((dctx A B Cc).snoc B) (.pair (.bv 0) (.bv 1) : ITm Empty Φ 4) (.product B Cc) := .pair .bv .bv
    have pv : Pure pe (.pair (.bv 0) (.bv 1) : ITm Empty Φ 4) := .pair .bv .bv
    have a₁ := Equiv.letBeta (pureEff := pe) (.inr pv) (.inr hv : HasType Φ Γ₀ ((dctx A B Cc).snoc B) (.inr (.pair (.bv 0) (.bv 1)) : ITm Empty Φ 4) (dS A B Cc)) (hD (δ := (dctx A B Cc).snoc B))
    have a₂ := case_inr (pe := pe) pv hv (.let₂ .bv (.pair (.inl .bv) .bv) :
      HasType Φ Γ₀ (((dctx A B Cc).snoc B).snoc (.product A Cc)) (.let₂ (.bv 0) (.pair (.inl (.bv 1)) (.bv 0))) (dP A B Cc))
      (.let₂ .bv (.pair (.inr .bv) .bv) :
        HasType Φ Γ₀ (((dctx A B Cc).snoc B).snoc (.product B Cc)) (.let₂ (.bv 0) (.pair (.inr (.bv 1)) (.bv 0))) (dP A B Cc))
    have a₃ := Equiv.pairBeta (pureEff := pe)
      (.bv : HasType Φ Γ₀ ((dctx A B Cc).snoc B) (.bv 0 : ITm Empty Φ 4) B) (.bv : HasType Φ Γ₀ ((dctx A B Cc).snoc B) (.bv 1) Cc)
      (.pair (.inr .bv) .bv : HasType Φ Γ₀ ((((dctx A B Cc).snoc B).snoc B).snoc Cc) (.pair (.inr (.bv 1)) (.bv 0)) (dP A B Cc))
    have a₄ := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 0 : ITm Empty Φ 4))
      (.bv : HasType Φ Γ₀ ((dctx A B Cc).snoc B) (.bv 0 : ITm Empty Φ 4) B)
      (.let₁ (.bv : HasType Φ Γ₀ (((dctx A B Cc).snoc B).snoc B) (.bv 2 : ITm Empty Φ 5) Cc)
        (.pair (.inr .bv) .bv : HasType Φ Γ₀ ((((dctx A B Cc).snoc B).snoc B).snoc Cc) (.pair (.inr (.bv 1)) (.bv 0)) (dP A B Cc)))
    have a₅ := Equiv.letBeta (pureEff := pe) (.bv : Pure pe (.bv 1 : ITm Empty Φ 4))
      (.bv : HasType Φ Γ₀ ((dctx A B Cc).snoc B) (.bv 1 : ITm Empty Φ 4) Cc)
      (.pair (.inr .bv) .bv : HasType Φ Γ₀ (((dctx A B Cc).snoc B).snoc Cc) (.pair (.inr (.bv 1)) (.bv 0) : ITm Empty Φ 5) (dP A B Cc))
    exact a₁.trans (a₂.trans (a₃.trans (a₄.trans a₅)))
  -- (4) the arms are the pair, split by its first component
  have heta : Equiv pe Γ₀ (dctx A B Cc) (.case (.bv 1) (.pair (.inl (.bv 0)) (.bv 1)) (.pair (.inr (.bv 0)) (.bv 1)))
      (.pair (.bv 1) (.bv 0) : ITm Empty Φ 3) (dP A B Cc) := by
    have hab : HasType Φ Γ₀ (dctx A B Cc) (.bv 1 : ITm Empty Φ 3) (.coprod A B) := .bv
    have hcs : HasType Φ Γ₀ (dctx A B Cc) (.case (.bv 1) (.inl (.bv 0)) (.inr (.bv 0)) : ITm Empty Φ 3) (.coprod A B) :=
      .case .bv (.inl .bv) (.inr .bv)
    have b₁ : Equiv pe Γ₀ (dctx A B Cc) (.pair (.case (.bv 1) (.inl (.bv 0)) (.inr (.bv 0))) (.bv 0) : ITm Empty Φ 3)
        (.pair (.bv 1) (.bv 0)) (dP A B Cc) := .pair (Equiv.caseEta hab) (.refl .bv)
    have b₂ := Equiv.letBeta (pureEff := pe) (.case .bv (.inl .bv) (.inr .bv) :
      Pure pe (.case (.bv 1) (.inl (.bv 0)) (.inr (.bv 0)) : ITm Empty Φ 3)) hcs
      (.pair .bv .bv : HasType Φ Γ₀ ((dctx A B Cc).snoc (.coprod A B)) (.pair (.bv 0) (.bv 1) : ITm Empty Φ 4) (dP A B Cc))
    have b₃ := Equiv.bindLetCase (pureEff := pe) hab (.inl .bv : HasType Φ Γ₀ ((dctx A B Cc).snoc A) (.inl (.bv 0)) (.coprod A B))
      (.inr .bv : HasType Φ Γ₀ ((dctx A B Cc).snoc B) (.inr (.bv 0)) (.coprod A B))
      (.pair .bv .bv : HasType Φ Γ₀ ((dctx A B Cc).snoc (.coprod A B)) (.pair (.bv 0) (.bv 1) : ITm Empty Φ 4) (dP A B Cc))
    have b₄ := Equiv.letBeta (pureEff := pe) (.inl .bv : Pure pe (.inl (.bv 0) : ITm Empty Φ 4))
      (.inl .bv : HasType Φ Γ₀ ((dctx A B Cc).snoc A) (.inl (.bv 0) : ITm Empty Φ 4) (.coprod A B))
      (.pair .bv .bv : HasType Φ Γ₀ (((dctx A B Cc).snoc A).snoc (.coprod A B)) (.pair (.bv 0) (.bv 2) : ITm Empty Φ 5) (dP A B Cc))
    have b₅ := Equiv.letBeta (pureEff := pe) (.inr .bv : Pure pe (.inr (.bv 0) : ITm Empty Φ 4))
      (.inr .bv : HasType Φ Γ₀ ((dctx A B Cc).snoc B) (.inr (.bv 0) : ITm Empty Φ 4) (.coprod A B))
      (.pair .bv .bv : HasType Φ Γ₀ (((dctx A B Cc).snoc B).snoc (.coprod A B)) (.pair (.bv 0) (.bv 2) : ITm Empty Φ 5) (dP A B Cc))
    have i₂ : ITm.instantiate (.pair (.bv 0) (.bv 1) : ITm Empty Φ 4) (.case (.bv 1) (.inl (.bv 0)) (.inr (.bv 0))) =
        .pair (.case (.bv 1) (.inl (.bv 0)) (.inr (.bv 0))) (.bv 0) := rfl
    have i₃ : ITm.underBinder (.pair (.bv 0) (.bv 1) : ITm Empty Φ 4) = .pair (.bv 0) (.bv 2) := rfl
    have i₄ : ITm.instantiate (.pair (.bv 0) (.bv 2) : ITm Empty Φ 5) (.inl (.bv 0)) = .pair (.inl (.bv 0)) (.bv 1) := rfl
    have i₅ : ITm.instantiate (.pair (.bv 0) (.bv 2) : ITm Empty Φ 5) (.inr (.bv 0)) = .pair (.inr (.bv 0)) (.bv 1) := rfl
    rw [i₂] at b₂
    rw [i₃] at b₃
    rw [i₄] at b₄
    rw [i₅] at b₅
    exact (Equiv.case (.refl hab) b₄.symm b₅.symm).trans (b₃.symm.trans (b₂.trans b₁))
  have s₃ : Equiv pe Γ₀ (dctx A B Cc) (.case (.bv 1)
      (.let₁ (.inl (.pair (.bv 0) (.bv 1))) (.case (.bv 0) (.let₂ (.bv 0) (.pair (.inl (.bv 1)) (.bv 0)))
        (.let₂ (.bv 0) (.pair (.inr (.bv 1)) (.bv 0)))))
      (.let₁ (.inr (.pair (.bv 0) (.bv 1))) (.case (.bv 0) (.let₂ (.bv 0) (.pair (.inl (.bv 1)) (.bv 0)))
        (.let₂ (.bv 0) (.pair (.inr (.bv 1)) (.bv 0))))) : ITm Empty Φ 3) (.pair (.bv 1) (.bv 0)) (dP A B Cc) :=
    (Equiv.case (.refl .bv) armL armR).trans heta
  exact s₁.trans ((Equiv.let₂ (.refl hp) (s₂.trans s₃)).trans (Equiv.pairEta hp))

/-- **Products distribute over sums.** -/
def Retract.distrib : Retract Φ pe (dP A B Cc) (dS A B Cc) where
  enc := distEnc
  dec := distDec
  encD := .let₂ .bv (.case .bv (.inl (.pair .bv .bv)) (.inr (.pair .bv .bv)))
  decD := .case .bv (.let₂ .bv (.pair (.inl .bv) .bv)) (.let₂ .bv (.pair (.inr .bv) .bv))
  encF := rfl
  decF := rfl
  ret := distrib_ret A B Cc

end Distrib

section Assemble

/-- **`A × E ⇄ A ⊗ E`** for `A` built from `unit` and sums. -/
def prodNorm : (A : Ty α) → isUC A = true → (E : Ty α) → Retract Φ pe (.product A E) (enumMul A E)
  | .unit, _, E => Retract.unitL E
  | .coprod A B, h, E =>
      have hA : isUC A = true := by simp only [isUC, Bool.and_eq_true] at h; exact h.1
      have hB : isUC B = true := by simp only [isUC, Bool.and_eq_true] at h; exact h.2
      (Retract.distrib A B E).trans (Retract.sumC (prodNorm A hA E) (prodNorm B hB E))
  | .base _, h, _ => absurd h (by simp [isUC])
  | .product _ _, h, _ => absurd h (by simp [isUC])
  | .empty, h, _ => absurd h (by simp [isUC])

/-- **The packet retracts onto its enumeration.** -/
def packNorm : (Ts : List (Ty α)) → (∀ T ∈ Ts, isUC T = true) → Retract Φ pe (packL Ts) (enumL Ts)
  | [], _ => Retract.refl .unit
  | T :: Ts, h =>
      (Retract.prodR T (packNorm Ts fun U hU => h U (List.mem_cons_of_mem T hU))).trans
        (prodNorm T (h T List.mem_cons_self) (enumL Ts))

/-- **A row with a `unit` argument and the registers' packet retracts onto
the packet's enumeration.** -/
def rowNorm (Ts : List (Ty α)) (h : ∀ T ∈ Ts, isUC T = true) : Retract Φ pe (regRowTy Ts) (enumL Ts) :=
  (Retract.unitL (packL Ts)).trans (packNorm Ts h)

/-- **A row with a finite argument and the registers' packet retracts onto
an enumeration**: `P × packL Ts ⇄ P ⊗ enumL Ts`. -/
def argNorm (P : Ty α) (hP : isUC P = true) (Ts : List (Ty α)) (h : ∀ T ∈ Ts, isUC T = true) :
    Retract Φ pe (argRowTy P Ts) (enumMul P (enumL Ts)) :=
  (Retract.prodR P (packNorm Ts h)).trans (prodNorm P hP (enumL Ts))

omit [HasTy Φ (Ty α)] in
theorem isEnum_enumMul : ∀ (A : Ty α), isUC A = true → ∀ {E : Ty α}, IsEnum E → IsEnum (enumMul A E)
  | .unit, _, _, hE => hE
  | .coprod A B, h, _, hE => by
    simp only [isUC, Bool.and_eq_true] at h
    exact .coprod (isEnum_enumMul A h.1 hE) (isEnum_enumMul B h.2 hE)
  | .base _, h, _, _ => absurd h (by simp [isUC])
  | .product _ _, h, _, _ => absurd h (by simp [isUC])
  | .empty, h, _, _ => absurd h (by simp [isUC])

omit [HasTy Φ (Ty α)] in
theorem isEnum_enumL : ∀ (Ts : List (Ty α)), (∀ T ∈ Ts, isUC T = true) → IsEnum (enumL Ts)
  | [], _ => .unit
  | T :: Ts, h => isEnum_enumMul T (h T List.mem_cons_self) (isEnum_enumL Ts fun U hU => h U (List.mem_cons_of_mem T hU))

end Assemble

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
