module

public import Silmaril.SSA.Krishnaswami.EEC.DualInvol.Defs
import Silmaril.Proofs.SSA.Krishnaswami.EEC.DualInvol

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/DualInvol.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section


namespace SSA

namespace EEC

variable {S : Sig}

section Hetero

variable {U : Side S}

theorem VEqH.case {Γ Γ' : Ctx S} {A A' : VTy S.Base} {B B' : VTy S.Base} {C C' : VTy S.Base}
    {v : Val S Γ (.sum A B)} {v' : Val S Γ' (.sum A' B')} {w₁ : Val S (A :: Γ) C}
    {w₁' : Val S (A' :: Γ') C'} {w₂ : Val S (B :: Γ) C} {w₂' : Val S (B' :: Γ') C'}
    (hv : VEqH U v v') (hw₁ : VEqH U w₁ w₁') (hw₂ : VEqH U w₂ w₂') :
    VEqH U (Val.case v w₁ w₂) (Val.case v' w₁' w₂') :=
  VEqH.proof_case hv hw₁ hw₂

theorem VEqH.abort {Γ Γ' : Ctx S} {C C' : VTy S.Base}
    {v : Val S Γ .zero} {v' : Val S Γ' .zero}
    (hC : C = C') (hv : VEqH U v v') :
    VEqH U (Val.abort (C := C) v) (Val.abort (C := C') v') :=
  VEqH.proof_abort hC hv

theorem CEqH.let_ {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {A A' : VTy S.Base} {P P' : CTy S.Base}
    {v : Val S Γ A} {v' : Val S Γ' A'} {t : Cmp S (A :: Γ) Δ P} {t' : Cmp S (A' :: Γ') Δ' P'}
    (hv : VEqH U v v') (ht : CEqH U t t') :
    CEqH U (Cmp.let_ v t) (Cmp.let_ v' t') :=
  CEqH.proof_let_ hv ht

theorem CEqH.letpair {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {A A' : VTy S.Base} {B B' : VTy S.Base}
    {P P' : CTy S.Base}
    {v : Val S Γ (.prod A B)} {v' : Val S Γ' (.prod A' B')} {t : Cmp S (B :: A :: Γ) Δ P}
    {t' : Cmp S (B' :: A' :: Γ') Δ' P'}
    (hv : VEqH U v v') (ht : CEqH U t t') :
    CEqH U (Cmp.letpair v t) (Cmp.letpair v' t') :=
  CEqH.proof_letpair hv ht

theorem CEqH.case {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {A A' : VTy S.Base} {B B' : VTy S.Base}
    {P P' : CTy S.Base}
    {v : Val S Γ (.sum A B)} {v' : Val S Γ' (.sum A' B')} {t₁ : Cmp S (A :: Γ) Δ P}
    {t₁' : Cmp S (A' :: Γ') Δ' P'} {t₂ : Cmp S (B :: Γ) Δ P} {t₂' : Cmp S (B' :: Γ') Δ' P'}
    (hv : VEqH U v v') (ht₁ : CEqH U t₁ t₁') (ht₂ : CEqH U t₂ t₂') :
    CEqH U (Cmp.case v t₁ t₂) (Cmp.case v' t₁' t₂') :=
  CEqH.proof_case hv ht₁ ht₂

theorem CEqH.abort {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base}
    {v : Val S Γ .zero} {v' : Val S Γ' .zero}
    (hΔ : Δ = Δ') (hP : P = P') (hv : VEqH U v v') :
    CEqH U (Cmp.abort (Δ := Δ) (P := P) v) (Cmp.abort (Δ := Δ') (P := P') v') :=
  CEqH.proof_abort hΔ hP hv

theorem CEqH.stoup {Γ Γ' : Ctx S} {P P' : CTy S.Base}
    (hΓ : Γ = Γ') (hP : P = P') :
    CEqH U ((Cmp.stoup : Cmp S Γ (some P) P)) ((Cmp.stoup : Cmp S Γ' (some P') P')) :=
  CEqH.proof_stoup hΓ hP

theorem CEqH.lapp {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} {Q Q' : CTy S.Base}
    {v : Val S Γ (.lolli P Q)} {v' : Val S Γ' (.lolli P' Q')} {t : Cmp S Γ Δ P}
    {t' : Cmp S Γ' Δ' P'}
    (hv : VEqH U v v') (ht : CEqH U t t') :
    CEqH U (Cmp.lapp v t) (Cmp.lapp v' t') :=
  CEqH.proof_lapp hv ht

theorem CEqH.slet {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} {Q Q' : CTy S.Base}
    {t : Cmp S Γ Δ P} {t' : Cmp S Γ' Δ' P'} {u : Cmp S Γ (some P) Q} {u' : Cmp S Γ' (some P') Q'}
    (ht : CEqH U t t') (hu : CEqH U u u') :
    CEqH U (Cmp.slet t u) (Cmp.slet t' u') :=
  CEqH.proof_slet ht hu

theorem CEqH.star {Γ Γ' : Ctx S}
    (hΓ : Γ = Γ') :
    CEqH U ((Cmp.star : Cmp S Γ none .one)) ((Cmp.star : Cmp S Γ' none .one)) := by
  subst hΓ
  exact ⟨.refl _⟩

theorem CEqH.letstar {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base}
    {t : Cmp S Γ Δ .one} {t' : Cmp S Γ' Δ' .one} {u : Cmp S Γ none P} {u' : Cmp S Γ' none P'}
    (ht : CEqH U t t') (hu : CEqH U u u') :
    CEqH U (Cmp.letstar t u) (Cmp.letstar t' u') :=
  CEqH.proof_letstar ht hu

theorem CEqH.tens {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {A A' : VTy S.Base} {P P' : CTy S.Base}
    {v : Val S Γ A} {v' : Val S Γ' A'} {t : Cmp S Γ Δ P} {t' : Cmp S Γ' Δ' P'}
    (hv : VEqH U v v') (ht : CEqH U t t') :
    CEqH U (Cmp.tens v t) (Cmp.tens v' t') :=
  CEqH.proof_tens hv ht

theorem CEqH.lettens {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {A A' : VTy S.Base} {P P' : CTy S.Base}
    {Q Q' : CTy S.Base}
    {t : Cmp S Γ Δ (.tensor A P)} {t' : Cmp S Γ' Δ' (.tensor A' P')} {u : Cmp S (A :: Γ) (some P) Q}
    {u' : Cmp S (A' :: Γ') (some P') Q'}
    (ht : CEqH U t t') (hu : CEqH U u u') :
    CEqH U (Cmp.lettens t u) (Cmp.lettens t' u') :=
  CEqH.proof_lettens ht hu

theorem CEqH.lam {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {A A' : VTy S.Base} {P P' : CTy S.Base}
    {t : Cmp S (A :: Γ) Δ P} {t' : Cmp S (A' :: Γ') Δ' P'}
    (ht : CEqH U t t') :
    CEqH U (Cmp.lam t) (Cmp.lam t') :=
  CEqH.proof_lam ht

theorem CEqH.app {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {A A' : VTy S.Base} {P P' : CTy S.Base}
    {t : Cmp S Γ Δ (.arr A P)} {t' : Cmp S Γ' Δ' (.arr A' P')} {v : Val S Γ A} {v' : Val S Γ' A'}
    (ht : CEqH U t t') (hv : VEqH U v v') :
    CEqH U (Cmp.app t v) (Cmp.app t' v') :=
  CEqH.proof_app ht hv

theorem CEqH.pair {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} {Q Q' : CTy S.Base}
    {t : Cmp S Γ Δ P} {t' : Cmp S Γ' Δ' P'} {u : Cmp S Γ Δ Q} {u' : Cmp S Γ' Δ' Q'}
    (ht : CEqH U t t') (hu : CEqH U u u') :
    CEqH U (Cmp.pair t u) (Cmp.pair t' u') :=
  CEqH.proof_pair ht hu

theorem CEqH.fst {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} {Q Q' : CTy S.Base}
    {t : Cmp S Γ Δ (.with_ P Q)} {t' : Cmp S Γ' Δ' (.with_ P' Q')}
    (ht : CEqH U t t') :
    CEqH U (Cmp.fst t) (Cmp.fst t') :=
  CEqH.proof_fst ht

theorem CEqH.snd {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} {Q Q' : CTy S.Base}
    {t : Cmp S Γ Δ (.with_ P Q)} {t' : Cmp S Γ' Δ' (.with_ P' Q')}
    (ht : CEqH U t t') :
    CEqH U (Cmp.snd t) (Cmp.snd t') :=
  CEqH.proof_snd ht

theorem CEqH.top {Γ Γ' : Ctx S} {Δ Δ' : Stoup S}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') :
    CEqH U ((Cmp.top : Cmp S Γ Δ .top)) ((Cmp.top : Cmp S Γ' Δ' .top)) :=
  CEqH.proof_top hΓ hΔ

theorem CEqH.inl {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} {Q Q' : CTy S.Base}
    {t : Cmp S Γ Δ P} {t' : Cmp S Γ' Δ' P'}
    (hQ : Q = Q') (ht : CEqH U t t') :
    CEqH U (Cmp.inl (Q := Q) t) (Cmp.inl (Q := Q') t') :=
  CEqH.proof_inl hQ ht

theorem CEqH.inr {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} {Q Q' : CTy S.Base}
    {t : Cmp S Γ Δ Q} {t' : Cmp S Γ' Δ' Q'}
    (hP : P = P') (ht : CEqH U t t') :
    CEqH U (Cmp.inr (P := P) t) (Cmp.inr (P := P') t') :=
  CEqH.proof_inr hP ht

theorem CEqH.match_ {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} {Q Q' : CTy S.Base}
    {R R' : CTy S.Base}
    {t : Cmp S Γ Δ (.oplus P Q)} {t' : Cmp S Γ' Δ' (.oplus P' Q')} {u₁ : Cmp S Γ (some P) R}
    {u₁' : Cmp S Γ' (some P') R'} {u₂ : Cmp S Γ (some Q) R} {u₂' : Cmp S Γ' (some Q') R'}
    (ht : CEqH U t t') (hu₁ : CEqH U u₁ u₁') (hu₂ : CEqH U u₂ u₂') :
    CEqH U (Cmp.match_ t u₁ u₂) (Cmp.match_ t' u₁' u₂') :=
  CEqH.proof_match_ ht hu₁ hu₂

theorem CEqH.absurd {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base}
    {t : Cmp S Γ Δ .empty} {t' : Cmp S Γ' Δ' .empty}
    (hP : P = P') (ht : CEqH U t t') :
    CEqH U (Cmp.absurd (P := P) t) (Cmp.absurd (P := P') t') :=
  CEqH.proof_absurd hP ht

theorem VEqH.popAt {Γ Γ' : Ctx S} (p : S.POp) {A A' B B' : VTy S.Base}
    (hA : ofTy (S.psrc p) = A) (hB : ofTy (S.ptrg p) = B) (hA' : ofTy (S.psrc p) = A')
    (hB' : ofTy (S.ptrg p) = B') {v : Val S Γ A} {v' : Val S Γ' A'} (hv : VEqH U v v') :
    VEqH U (Val.popAt p hA hB v) (Val.popAt p hA' hB' v') :=
  VEqH.proof_popAt p hA hB hA' hB' hv

theorem CEqH.opdAt {Γ Γ' : Ctx S} (f : S.EOp) {A A' B B' : VTy S.Base}
    (hA : ofTy (S.esrc f) = A) (hB : ofTy (S.etrg f) = B) (hA' : ofTy (S.esrc f) = A')
    (hB' : ofTy (S.etrg f) = B') {v : Val S Γ A} {v' : Val S Γ' A'} (hv : VEqH U v v') :
    CEqH U (Cmp.opdAt f hA hB v) (Cmp.opdAt f hA' hB' v') :=
  CEqH.proof_opdAt f hA hB hA' hB' hv

theorem CEqH.oplAt {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} (f : S.EOp) {A A' B B' : VTy S.Base}
    (hA : ofTy (S.esrc f) = A) (hB : ofTy (S.etrg f) = B) (hA' : ofTy (S.esrc f) = A')
    (hB' : ofTy (S.etrg f) = B') {v : Val S Γ A} {v' : Val S Γ' A'}
    {t : Cmp S Γ Δ (.arr B .ans)} {t' : Cmp S Γ' Δ' (.arr B' .ans)} (hv : VEqH U v v')
    (ht : CEqH U t t') : CEqH U (Cmp.oplAt f hA hB v t) (Cmp.oplAt f hA' hB' v' t') :=
  CEqH.proof_oplAt f hA hB hA' hB' hv ht

theorem CEqH.iterAt {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {S₁ S₁' S₂ S₂' : RTy S.Base}
    {P₁ P₁' P₂ P₂' : CTy S.Base} (e₁ : S₁ = S₁') (e₂ : S₂ = S₂') (h₁ : S₁.toC = P₁)
    (h₂ : S₂.toC = P₂) (h₁' : S₁'.toC = P₁') (h₂' : S₂'.toC = P₂') {s : Cmp S Γ Δ P₁}
    {s' : Cmp S Γ' Δ' P₁'} {t : Cmp S Γ (some P₁) (.oplus P₂ P₁)}
    {t' : Cmp S Γ' (some P₁') (.oplus P₂' P₁')} (hs : CEqH U s s') (ht : CEqH U t t') :
    CEqH U (Cmp.iterAt h₁ h₂ s t) (Cmp.iterAt h₁' h₂' s' t') :=
  CEqH.proof_iterAt e₁ e₂ h₁ h₂ h₁' h₂' hs ht

theorem CEqH.fixAt {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {L L' M M' : LTy S.Base}
    {P P' Q Q' : CTy S.Base} (e₁ : L = L') (e₂ : M = M') (hL : L.toC = P) (hM : M.toC = Q)
    (hL' : L'.toC = P') (hM' : M'.toC = Q') {s : Cmp S Γ Δ P} {s' : Cmp S Γ' Δ' P'}
    {t : Cmp S Γ (some (.with_ P Q)) Q} {t' : Cmp S Γ' (some (.with_ P' Q')) Q'}
    (hs : CEqH U s s') (ht : CEqH U t t') :
    CEqH U (Cmp.fixAt hL hM s t) (Cmp.fixAt hL' hM' s' t') :=
  CEqH.proof_fixAt e₁ e₂ hL hM hL' hM' hs ht

/-- Substitution for the stoup is a congruence. -/
theorem CEqH.ssubst {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' Q Q' : CTy S.Base}
    {u : Cmp S Γ (some P) Q} {u' : Cmp S Γ' (some P') Q'} {t : Cmp S Γ Δ P}
    {t' : Cmp S Γ' Δ' P'} (hu : CEqH U u u') (ht : CEqH U t t') :
    CEqH U (u.ssubst t) (u'.ssubst t') :=
  CEqH.proof_ssubst hu ht

end Hetero

/-- The stoup of `tᶜᶜ` is `Stoup.dd` of the stoup of `t`. -/
theorem Stoup.dc_dc : (Δ : Stoup S) → some (Stoup.dc Δ).dc = Stoup.dd Δ :=
  Stoup.proof_dc_dc

@[simp] theorem Cmp.hat_some {Γ : Ctx S} {P Q : CTy S.Base} (t : Cmp S Γ (some P) Q) :
    t.hat = t :=
  Cmp.proof_hat_some t

@[simp] theorem Cmp.hat_none {Γ : Ctx S} {Q : CTy S.Base} (t : Cmp S Γ none Q) :
    t.hat = .letstar .stoup t :=
  Cmp.proof_hat_none t

section Hat

variable {U : Side S}

/-- Remark (2) of 7.6, the general form: a computation `e` with stoup `k : I` is `let ∗ = k; t`
as soon as `e[∗/k] = t`.  By I-η. -/
theorem CEq.letstar_stoup_of {Γ : Ctx S} {Q : CTy S.Base} {e : Cmp S Γ (some .one) Q}
    {t : Cmp S Γ none Q} (h : CEq U (e.ssubst .star) t) : CEq U e (.letstar .stoup t) :=
  CEq.proof_letstar_stoup_of h

/-- `k = let ∗ = k; ∗`, by I-η. -/
theorem Cmp.hat_star {Γ : Ctx S} :
    CEq U (Cmp.stoup : Cmp S Γ (some .one) .one) (Cmp.star : Cmp S Γ none .one).hat :=
  Cmp.proof_hat_star

/-! Remark (2) for each term former: the former applied to `t̂₁, …` is `t̂`. -/

theorem Cmp.hat_let {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {A : VTy S.Base} (v : Val S Γ A)
    (t : Cmp S (A :: Γ) Δ Q) :
    CEq U (Cmp.let_ v t.hat) (Cmp.let_ v t).hat :=
  Cmp.proof_hat_let v t

theorem Cmp.hat_letpair {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {A B : VTy S.Base}
    (v : Val S Γ (.prod A B)) (t : Cmp S (B :: A :: Γ) Δ Q) :
    CEq U (Cmp.letpair v t.hat) (Cmp.letpair v t).hat :=
  Cmp.proof_hat_letpair v t

theorem Cmp.hat_case {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {A B : VTy S.Base}
    (v : Val S Γ (.sum A B)) (t₁ : Cmp S (A :: Γ) Δ Q) (t₂ : Cmp S (B :: Γ) Δ Q) :
    CEq U (Cmp.case v t₁.hat t₂.hat) (Cmp.case v t₁ t₂).hat :=
  Cmp.proof_hat_case v t₁ t₂

theorem Cmp.hat_abort {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} (v : Val S Γ .zero) :
    CEq U (Cmp.abort (Δ := Stoup.dd Δ) (P := Q) v) (Cmp.abort (Δ := Δ) (P := Q) v).hat :=
  Cmp.proof_hat_abort v

theorem Cmp.hat_lapp {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {P : CTy S.Base}
    (v : Val S Γ (.lolli P Q)) (t : Cmp S Γ Δ P) :
    CEq U (Cmp.lapp v t.hat) (Cmp.lapp v t).hat :=
  Cmp.proof_hat_lapp v t

theorem Cmp.hat_slet {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {P : CTy S.Base} (t : Cmp S Γ Δ P)
    (u : Cmp S Γ (some P) Q) :
    CEq U (Cmp.slet t.hat u) (Cmp.slet t u).hat :=
  Cmp.proof_hat_slet t u

theorem Cmp.hat_letstar {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} (t : Cmp S Γ Δ .one)
    (u : Cmp S Γ none Q) :
    CEq U (Cmp.letstar t.hat u) (Cmp.letstar t u).hat :=
  Cmp.proof_hat_letstar t u

theorem Cmp.hat_tens {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {A : VTy S.Base} (v : Val S Γ A)
    (t : Cmp S Γ Δ Q) :
    CEq U (Cmp.tens v t.hat) (Cmp.tens v t).hat :=
  Cmp.proof_hat_tens v t

theorem Cmp.hat_lettens {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {A : VTy S.Base} {P : CTy S.Base}
    (t : Cmp S Γ Δ (.tensor A P)) (u : Cmp S (A :: Γ) (some P) Q) :
    CEq U (Cmp.lettens t.hat u) (Cmp.lettens t u).hat :=
  Cmp.proof_hat_lettens t u

theorem Cmp.hat_lam {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {A : VTy S.Base}
    (t : Cmp S (A :: Γ) Δ Q) :
    CEq U (Cmp.lam t.hat) (Cmp.lam t).hat :=
  Cmp.proof_hat_lam t

theorem Cmp.hat_app {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {A : VTy S.Base}
    (t : Cmp S Γ Δ (.arr A Q)) (v : Val S Γ A) :
    CEq U (Cmp.app t.hat v) (Cmp.app t v).hat :=
  Cmp.proof_hat_app t v

theorem Cmp.hat_pair {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {P : CTy S.Base} (t : Cmp S Γ Δ P)
    (u : Cmp S Γ Δ Q) :
    CEq U (Cmp.pair t.hat u.hat) (Cmp.pair t u).hat :=
  Cmp.proof_hat_pair t u

theorem Cmp.hat_fst {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {P : CTy S.Base}
    (t : Cmp S Γ Δ (.with_ Q P)) :
    CEq U (Cmp.fst t.hat) (Cmp.fst t).hat :=
  Cmp.proof_hat_fst t

theorem Cmp.hat_snd {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {P : CTy S.Base}
    (t : Cmp S Γ Δ (.with_ P Q)) :
    CEq U (Cmp.snd t.hat) (Cmp.snd t).hat :=
  Cmp.proof_hat_snd t

theorem Cmp.hat_top {Γ : Ctx S} {Δ : Stoup S} :
    CEq U (Cmp.top : Cmp S Γ (Stoup.dd Δ) .top) (Cmp.top : Cmp S Γ Δ .top).hat :=
  Cmp.proof_hat_top

theorem Cmp.hat_inl {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {P : CTy S.Base} (t : Cmp S Γ Δ Q) :
    CEq U (Cmp.inl (Q := P) t.hat) (Cmp.inl (Q := P) t).hat :=
  Cmp.proof_hat_inl t

theorem Cmp.hat_inr {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {P : CTy S.Base} (t : Cmp S Γ Δ Q) :
    CEq U (Cmp.inr (P := P) t.hat) (Cmp.inr (P := P) t).hat :=
  Cmp.proof_hat_inr t

theorem Cmp.hat_match {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {P P' : CTy S.Base}
    (t : Cmp S Γ Δ (.oplus P P')) (u₁ : Cmp S Γ (some P) Q) (u₂ : Cmp S Γ (some P') Q) :
    CEq U (Cmp.match_ t.hat u₁ u₂) (Cmp.match_ t u₁ u₂).hat :=
  Cmp.proof_hat_match t u₁ u₂

theorem Cmp.hat_absurd {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} (t : Cmp S Γ Δ .empty) :
    CEq U (Cmp.absurd (P := Q) t.hat) (Cmp.absurd (P := Q) t).hat :=
  Cmp.proof_hat_absurd t

theorem Cmp.hat_opl {Γ : Ctx S} {Δ : Stoup S} (f : S.EOp) (v : Val S Γ (ofTy (S.esrc f)))
    (t : Cmp S Γ Δ (.arr (ofTy (S.etrg f)) .ans)) :
    CEq U (Cmp.opl f v t.hat) (Cmp.opl f v t).hat :=
  Cmp.proof_hat_opl f v t

theorem Cmp.hat_iter {Γ : Ctx S} {Δ : Stoup S} {S₁ S₂ : RTy S.Base} (s : Cmp S Γ Δ S₁.toC)
    (t : Cmp S Γ (some S₁.toC) (.oplus S₂.toC S₁.toC)) :
    CEq U (Cmp.iter (S₂ := S₂) s.hat t) (Cmp.iter (S₂ := S₂) s t).hat :=
  Cmp.proof_hat_iter s t

theorem Cmp.hat_fix {Γ : Ctx S} {Δ : Stoup S} {L M : LTy S.Base} (s : Cmp S Γ Δ L.toC)
    (t : Cmp S Γ (some (.with_ L.toC M.toC)) M.toC) :
    CEq U (Cmp.fix (M := M) s.hat t) (Cmp.fix (M := M) s t).hat :=
  Cmp.proof_hat_fix s t

end Hat

/-! ## 7.6: the involution -/

/-- `xᵛᵛ` is `x`. -/
theorem Var.dv_dv_heq : ∀ {Γ : Ctx S} {A : VTy S.Base} (x : Var Γ A), HEq x.dv.dv x :=
  @Var.proof_dv_dv_heq S

/-- 7.6(i), across `Γᵛᵛ = Γ` and `Aᵛᵛ = A`: `vᵛᵛ = v`. -/
theorem Val.dv_dv_veqH (U : Side S) : ∀ {Γ : Ctx S} {A : VTy S.Base} (v : Val S Γ A),
    VEqH U v.dv.dv v :=
  @Val.proof_dv_dv_veqH S U
/-- 7.6(ii) and (iii), across `Γᵛᵛ = Γ`, `Pᶜᶜ = P` and `Qᶜᶜ = Q`: `tᶜᶜ = t̂`, where `t̂` is
`t[k/z]` if `t` has the stoup `z`, and `let ∗ = k; t` if the stoup of `t` is empty. -/
theorem Cmp.dc_dc_ceqH (U : Side S) : ∀ {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base}
    (t : Cmp S Γ Δ Q), CEqH U t.dc.dc t.hat :=
  @Cmp.proof_dc_dc_ceqH S U

/-! ### The statements of proofs.md, with transports -/

/-- 7.6(i): `vᵛᵛ = v`, an equation of EEC† between `v` and the transport of `vᵛᵛ` along
`Γᵛᵛ = Γ` and `Aᵛᵛ = A`. -/
theorem VEq.dv_dv (U : Side S) {Γ : Ctx S} {A : VTy S.Base} (v : Val S Γ A) :
    VEq U (v.dv.dv.cast (Ctx.dv_dv Γ) (VTy.dv_dv A)) v :=
  (VEqH.iff_cast _ _).1 (Val.dv_dv_veqH U v)

/-- 7.6(ii): `tᶜᶜ = t[k/z]` for `Γ | z : P ⊢ t : Q`, an equation of EEC† between `t` and the
transport of `tᶜᶜ` along `Γᵛᵛ = Γ`, `Pᶜᶜ = P` and `Qᶜᶜ = Q`.  The stoup variable has no name,
so `t[k/z]` is `t`. -/
theorem CEq.dc_dc_stoup (U : Side S) {Γ : Ctx S} {P Q : CTy S.Base} (t : Cmp S Γ (some P) Q) :
    CEq U (t.dc.dc.cast (Ctx.dv_dv Γ) (congrArg some (CTy.dc_dc P)) (CTy.dc_dc Q)) t :=
  CEq.proof_dc_dc_stoup U t

/-- 7.6(iii): `tᶜᶜ = let ∗ = k; t` for `Γ | − ⊢ t : Q`, in stoup `k : I`.  The stoup of `tᶜᶜ` is
`k : Rᶜ`, and `Rᶜ` is `I` by definition, so only the context and the type are transported. -/
theorem CEq.dc_dc_empty (U : Side S) {Γ : Ctx S} {Q : CTy S.Base} (t : Cmp S Γ none Q) :
    CEq U (t.dc.dc.cast (Ctx.dv_dv Γ) rfl (CTy.dc_dc Q)) (.letstar .stoup t) :=
  CEq.proof_dc_dc_empty U t

/-- The remark after 7.6: `t = tᶜᶜ[∗/k]` for `Γ | − ⊢ t : Q`, by I-β. -/
theorem CEq.dc_dc_star (U : Side S) {Γ : Ctx S} {Q : CTy S.Base} (t : Cmp S Γ none Q) :
    CEq U ((t.dc.dc.cast (Ctx.dv_dv Γ) rfl (CTy.dc_dc Q)).ssubst .star) t :=
  CEq.proof_dc_dc_star U t

/-! ## Consequence: the translation reflects the equations

Not an item of proofs.md §7.6: 7.5 applied to the translated equation, and the involution.
With 7.5 it says that `t = t'` is provable if and only if `tᶜ = t'ᶜ` is. -/

/-- If `vᵛ = v'ᵛ` then `v = v'`. -/
theorem VEq.of_dv {U U' : Side S} (hU' : U'.Dual U) {Γ : Ctx S} {A : VTy S.Base}
    {v v' : Val S Γ A} (h : VEq U' v.dv v'.dv) : VEq U v v' :=
  (VEq.dv_dv U v).symm.trans ((VEq.cast U _ _ (VEq.dv hU' h)).trans (VEq.dv_dv U v'))

/-- If `tᶜ = t'ᶜ` then `t = t'`. -/
theorem CEq.of_dc {U U' : Side S} (hU' : U'.Dual U) {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base}
    {t t' : Cmp S Γ Δ P} (h : CEq U' t.dc t'.dc) : CEq U t t' :=
  CEq.proof_of_dc hU' h

/-- `v = v'` if and only if `vᵛ = v'ᵛ`. -/
theorem VEq.dv_iff {U U' : Side S} (hU : U.Dual U') (hU' : U'.Dual U) {Γ : Ctx S}
    {A : VTy S.Base} {v v' : Val S Γ A} : VEq U' v.dv v'.dv ↔ VEq U v v' :=
  ⟨VEq.of_dv hU', VEq.dv hU⟩

/-- `t = t'` if and only if `tᶜ = t'ᶜ`. -/
theorem CEq.dc_iff {U U' : Side S} (hU : U.Dual U') (hU' : U'.Dual U) {Γ : Ctx S}
    {Δ : Stoup S} {P : CTy S.Base} {t t' : Cmp S Γ Δ P} : CEq U' t.dc t'.dc ↔ CEq U t t' :=
  ⟨CEq.of_dc hU', CEq.dc hU⟩

/-- In the theory of the notes, `t = t'` if and only if `tᶜ = t'ᶜ`. -/
theorem CEq.dc_iff_pure {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {t t' : Cmp S Γ Δ P} :
    CEq Side.pure t.dc t'.dc ↔ CEq Side.pure t t' :=
  CEq.dc_iff Side.pure_dual Side.pure_dual

/-- In the theory of the notes, `v = v'` if and only if `vᵛ = v'ᵛ`. -/
theorem VEq.dv_iff_pure {Γ : Ctx S} {A : VTy S.Base} {v v' : Val S Γ A} :
    VEq Side.pure v.dv v'.dv ↔ VEq Side.pure v v' :=
  VEq.dv_iff Side.pure_dual Side.pure_dual

end EEC

end SSA
