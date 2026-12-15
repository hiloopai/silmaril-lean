module

public import Silmaril.SSA.Krishnaswami.EEC.DualInvol.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/DualInvol.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section


namespace SSA

namespace EEC

variable {S : Sig}

section Hetero

variable {U : Side S}

theorem VEqH.proof_case {Γ Γ' : Ctx S} {A A' : VTy S.Base} {B B' : VTy S.Base} {C C' : VTy S.Base}
    {v : Val S Γ (.sum A B)} {v' : Val S Γ' (.sum A' B')} {w₁ : Val S (A :: Γ) C}
    {w₁' : Val S (A' :: Γ') C'} {w₂ : Val S (B :: Γ) C} {w₂' : Val S (B' :: Γ') C'}
    (hv : VEqH U v v') (hw₁ : VEqH U w₁ w₁') (hw₂ : VEqH U w₂ w₂') :
    VEqH U (Val.case v w₁ w₂) (Val.case v' w₁' w₂') := by
  obtain ⟨hv⟩ := hv
  obtain ⟨hw₁⟩ := hw₁
  obtain ⟨hw₂⟩ := hw₂
  exact ⟨.case_congr hv hw₁ hw₂⟩

theorem VEqH.proof_abort {Γ Γ' : Ctx S} {C C' : VTy S.Base}
    {v : Val S Γ .zero} {v' : Val S Γ' .zero}
    (hC : C = C') (hv : VEqH U v v') :
    VEqH U (Val.abort (C := C) v) (Val.abort (C := C') v') := by
  obtain ⟨hv⟩ := hv
  subst hC
  exact ⟨.abort_congr hv⟩

theorem CEqH.proof_let_ {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {A A' : VTy S.Base} {P P' : CTy S.Base}
    {v : Val S Γ A} {v' : Val S Γ' A'} {t : Cmp S (A :: Γ) Δ P} {t' : Cmp S (A' :: Γ') Δ' P'}
    (hv : VEqH U v v') (ht : CEqH U t t') :
    CEqH U (Cmp.let_ v t) (Cmp.let_ v' t') := by
  obtain ⟨hv⟩ := hv
  obtain ⟨ht⟩ := ht
  exact ⟨.let_congr hv ht⟩

theorem CEqH.proof_letpair {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {A A' : VTy S.Base} {B B' : VTy S.Base}
    {P P' : CTy S.Base}
    {v : Val S Γ (.prod A B)} {v' : Val S Γ' (.prod A' B')} {t : Cmp S (B :: A :: Γ) Δ P}
    {t' : Cmp S (B' :: A' :: Γ') Δ' P'}
    (hv : VEqH U v v') (ht : CEqH U t t') :
    CEqH U (Cmp.letpair v t) (Cmp.letpair v' t') := by
  obtain ⟨hv⟩ := hv
  obtain ⟨ht⟩ := ht
  exact ⟨.letpair_congr hv ht⟩

theorem CEqH.proof_case {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {A A' : VTy S.Base} {B B' : VTy S.Base}
    {P P' : CTy S.Base}
    {v : Val S Γ (.sum A B)} {v' : Val S Γ' (.sum A' B')} {t₁ : Cmp S (A :: Γ) Δ P}
    {t₁' : Cmp S (A' :: Γ') Δ' P'} {t₂ : Cmp S (B :: Γ) Δ P} {t₂' : Cmp S (B' :: Γ') Δ' P'}
    (hv : VEqH U v v') (ht₁ : CEqH U t₁ t₁') (ht₂ : CEqH U t₂ t₂') :
    CEqH U (Cmp.case v t₁ t₂) (Cmp.case v' t₁' t₂') := by
  obtain ⟨hv⟩ := hv
  obtain ⟨ht₁⟩ := ht₁
  obtain ⟨ht₂⟩ := ht₂
  exact ⟨.case_congr hv ht₁ ht₂⟩

theorem CEqH.proof_abort {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base}
    {v : Val S Γ .zero} {v' : Val S Γ' .zero}
    (hΔ : Δ = Δ') (hP : P = P') (hv : VEqH U v v') :
    CEqH U (Cmp.abort (Δ := Δ) (P := P) v) (Cmp.abort (Δ := Δ') (P := P') v') := by
  obtain ⟨hv⟩ := hv
  subst hΔ
  subst hP
  exact ⟨.abort_congr hv⟩

theorem CEqH.proof_stoup {Γ Γ' : Ctx S} {P P' : CTy S.Base}
    (hΓ : Γ = Γ') (hP : P = P') :
    CEqH U ((Cmp.stoup : Cmp S Γ (some P) P)) ((Cmp.stoup : Cmp S Γ' (some P') P')) := by
  subst hΓ
  subst hP
  exact ⟨.refl _⟩

theorem CEqH.proof_lapp {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} {Q Q' : CTy S.Base}
    {v : Val S Γ (.lolli P Q)} {v' : Val S Γ' (.lolli P' Q')} {t : Cmp S Γ Δ P}
    {t' : Cmp S Γ' Δ' P'}
    (hv : VEqH U v v') (ht : CEqH U t t') :
    CEqH U (Cmp.lapp v t) (Cmp.lapp v' t') := by
  obtain ⟨hv⟩ := hv
  obtain ⟨ht⟩ := ht
  exact ⟨.lapp_congr hv ht⟩

theorem CEqH.proof_slet {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} {Q Q' : CTy S.Base}
    {t : Cmp S Γ Δ P} {t' : Cmp S Γ' Δ' P'} {u : Cmp S Γ (some P) Q} {u' : Cmp S Γ' (some P') Q'}
    (ht : CEqH U t t') (hu : CEqH U u u') :
    CEqH U (Cmp.slet t u) (Cmp.slet t' u') := by
  obtain ⟨ht⟩ := ht
  obtain ⟨hu⟩ := hu
  exact ⟨.slet_congr ht hu⟩

theorem CEqH.proof_letstar {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base}
    {t : Cmp S Γ Δ .one} {t' : Cmp S Γ' Δ' .one} {u : Cmp S Γ none P} {u' : Cmp S Γ' none P'}
    (ht : CEqH U t t') (hu : CEqH U u u') :
    CEqH U (Cmp.letstar t u) (Cmp.letstar t' u') := by
  obtain ⟨ht⟩ := ht
  obtain ⟨hu⟩ := hu
  exact ⟨.letstar_congr ht hu⟩

theorem CEqH.proof_tens {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {A A' : VTy S.Base} {P P' : CTy S.Base}
    {v : Val S Γ A} {v' : Val S Γ' A'} {t : Cmp S Γ Δ P} {t' : Cmp S Γ' Δ' P'}
    (hv : VEqH U v v') (ht : CEqH U t t') :
    CEqH U (Cmp.tens v t) (Cmp.tens v' t') := by
  obtain ⟨hv⟩ := hv
  obtain ⟨ht⟩ := ht
  exact ⟨.tens_congr hv ht⟩

theorem CEqH.proof_lettens {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {A A' : VTy S.Base} {P P' : CTy S.Base}
    {Q Q' : CTy S.Base}
    {t : Cmp S Γ Δ (.tensor A P)} {t' : Cmp S Γ' Δ' (.tensor A' P')} {u : Cmp S (A :: Γ) (some P) Q}
    {u' : Cmp S (A' :: Γ') (some P') Q'}
    (ht : CEqH U t t') (hu : CEqH U u u') :
    CEqH U (Cmp.lettens t u) (Cmp.lettens t' u') := by
  obtain ⟨ht⟩ := ht
  obtain ⟨hu⟩ := hu
  exact ⟨.lettens_congr ht hu⟩

theorem CEqH.proof_lam {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {A A' : VTy S.Base} {P P' : CTy S.Base}
    {t : Cmp S (A :: Γ) Δ P} {t' : Cmp S (A' :: Γ') Δ' P'}
    (ht : CEqH U t t') :
    CEqH U (Cmp.lam t) (Cmp.lam t') := by
  obtain ⟨ht⟩ := ht
  exact ⟨.lam_congr ht⟩

theorem CEqH.proof_app {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {A A' : VTy S.Base} {P P' : CTy S.Base}
    {t : Cmp S Γ Δ (.arr A P)} {t' : Cmp S Γ' Δ' (.arr A' P')} {v : Val S Γ A} {v' : Val S Γ' A'}
    (ht : CEqH U t t') (hv : VEqH U v v') :
    CEqH U (Cmp.app t v) (Cmp.app t' v') := by
  obtain ⟨ht⟩ := ht
  obtain ⟨hv⟩ := hv
  exact ⟨.app_congr ht hv⟩

theorem CEqH.proof_pair {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} {Q Q' : CTy S.Base}
    {t : Cmp S Γ Δ P} {t' : Cmp S Γ' Δ' P'} {u : Cmp S Γ Δ Q} {u' : Cmp S Γ' Δ' Q'}
    (ht : CEqH U t t') (hu : CEqH U u u') :
    CEqH U (Cmp.pair t u) (Cmp.pair t' u') := by
  obtain ⟨ht⟩ := ht
  obtain ⟨hu⟩ := hu
  exact ⟨.pair_congr ht hu⟩

theorem CEqH.proof_fst {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} {Q Q' : CTy S.Base}
    {t : Cmp S Γ Δ (.with_ P Q)} {t' : Cmp S Γ' Δ' (.with_ P' Q')}
    (ht : CEqH U t t') :
    CEqH U (Cmp.fst t) (Cmp.fst t') := by
  obtain ⟨ht⟩ := ht
  exact ⟨.fst_congr ht⟩

theorem CEqH.proof_snd {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} {Q Q' : CTy S.Base}
    {t : Cmp S Γ Δ (.with_ P Q)} {t' : Cmp S Γ' Δ' (.with_ P' Q')}
    (ht : CEqH U t t') :
    CEqH U (Cmp.snd t) (Cmp.snd t') := by
  obtain ⟨ht⟩ := ht
  exact ⟨.snd_congr ht⟩

theorem CEqH.proof_top {Γ Γ' : Ctx S} {Δ Δ' : Stoup S}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') :
    CEqH U ((Cmp.top : Cmp S Γ Δ .top)) ((Cmp.top : Cmp S Γ' Δ' .top)) := by
  subst hΓ
  subst hΔ
  exact ⟨.refl _⟩

theorem CEqH.proof_inl {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} {Q Q' : CTy S.Base}
    {t : Cmp S Γ Δ P} {t' : Cmp S Γ' Δ' P'}
    (hQ : Q = Q') (ht : CEqH U t t') :
    CEqH U (Cmp.inl (Q := Q) t) (Cmp.inl (Q := Q') t') := by
  obtain ⟨ht⟩ := ht
  subst hQ
  exact ⟨.inl_congr ht⟩

theorem CEqH.proof_inr {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} {Q Q' : CTy S.Base}
    {t : Cmp S Γ Δ Q} {t' : Cmp S Γ' Δ' Q'}
    (hP : P = P') (ht : CEqH U t t') :
    CEqH U (Cmp.inr (P := P) t) (Cmp.inr (P := P') t') := by
  obtain ⟨ht⟩ := ht
  subst hP
  exact ⟨.inr_congr ht⟩

theorem CEqH.proof_match_ {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base} {Q Q' : CTy S.Base}
    {R R' : CTy S.Base}
    {t : Cmp S Γ Δ (.oplus P Q)} {t' : Cmp S Γ' Δ' (.oplus P' Q')} {u₁ : Cmp S Γ (some P) R}
    {u₁' : Cmp S Γ' (some P') R'} {u₂ : Cmp S Γ (some Q) R} {u₂' : Cmp S Γ' (some Q') R'}
    (ht : CEqH U t t') (hu₁ : CEqH U u₁ u₁') (hu₂ : CEqH U u₂ u₂') :
    CEqH U (Cmp.match_ t u₁ u₂) (Cmp.match_ t' u₁' u₂') := by
  obtain ⟨ht⟩ := ht
  obtain ⟨hu₁⟩ := hu₁
  obtain ⟨hu₂⟩ := hu₂
  exact ⟨.match_congr ht hu₁ hu₂⟩

theorem CEqH.proof_absurd {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' : CTy S.Base}
    {t : Cmp S Γ Δ .empty} {t' : Cmp S Γ' Δ' .empty}
    (hP : P = P') (ht : CEqH U t t') :
    CEqH U (Cmp.absurd (P := P) t) (Cmp.absurd (P := P') t') := by
  obtain ⟨ht⟩ := ht
  subst hP
  exact ⟨.absurd_congr ht⟩

theorem VEqH.proof_popAt {Γ Γ' : Ctx S} (p : S.POp) {A A' B B' : VTy S.Base}
    (hA : ofTy (S.psrc p) = A) (hB : ofTy (S.ptrg p) = B) (hA' : ofTy (S.psrc p) = A')
    (hB' : ofTy (S.ptrg p) = B') {v : Val S Γ A} {v' : Val S Γ' A'} (hv : VEqH U v v') :
    VEqH U (Val.popAt p hA hB v) (Val.popAt p hA' hB' v') := by
  obtain ⟨hv⟩ := hv
  subst hB; subst hB'
  exact ⟨VEq.popAt_congr U p _ _ hv⟩

theorem CEqH.proof_opdAt {Γ Γ' : Ctx S} (f : S.EOp) {A A' B B' : VTy S.Base}
    (hA : ofTy (S.esrc f) = A) (hB : ofTy (S.etrg f) = B) (hA' : ofTy (S.esrc f) = A')
    (hB' : ofTy (S.etrg f) = B') {v : Val S Γ A} {v' : Val S Γ' A'} (hv : VEqH U v v') :
    CEqH U (Cmp.opdAt f hA hB v) (Cmp.opdAt f hA' hB' v') := by
  obtain ⟨hv⟩ := hv
  subst hB; subst hB'
  exact ⟨CEq.opdAt_congr U f _ _ hv⟩

theorem CEqH.proof_oplAt {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} (f : S.EOp) {A A' B B' : VTy S.Base}
    (hA : ofTy (S.esrc f) = A) (hB : ofTy (S.etrg f) = B) (hA' : ofTy (S.esrc f) = A')
    (hB' : ofTy (S.etrg f) = B') {v : Val S Γ A} {v' : Val S Γ' A'}
    {t : Cmp S Γ Δ (.arr B .ans)} {t' : Cmp S Γ' Δ' (.arr B' .ans)} (hv : VEqH U v v')
    (ht : CEqH U t t') : CEqH U (Cmp.oplAt f hA hB v t) (Cmp.oplAt f hA' hB' v' t') := by
  obtain ⟨hv⟩ := hv
  obtain ⟨ht⟩ := ht
  exact ⟨CEq.oplAt_congr U f _ _ hv ht⟩

theorem CEqH.proof_iterAt {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {S₁ S₁' S₂ S₂' : RTy S.Base}
    {P₁ P₁' P₂ P₂' : CTy S.Base} (e₁ : S₁ = S₁') (e₂ : S₂ = S₂') (h₁ : S₁.toC = P₁)
    (h₂ : S₂.toC = P₂) (h₁' : S₁'.toC = P₁') (h₂' : S₂'.toC = P₂') {s : Cmp S Γ Δ P₁}
    {s' : Cmp S Γ' Δ' P₁'} {t : Cmp S Γ (some P₁) (.oplus P₂ P₁)}
    {t' : Cmp S Γ' (some P₁') (.oplus P₂' P₁')} (hs : CEqH U s s') (ht : CEqH U t t') :
    CEqH U (Cmp.iterAt h₁ h₂ s t) (Cmp.iterAt h₁' h₂' s' t') := by
  subst e₁; subst e₂
  obtain ⟨hs⟩ := hs
  obtain ⟨ht⟩ := ht
  exact ⟨CEq.iterAt_congr U _ _ hs ht⟩

theorem CEqH.proof_fixAt {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {L L' M M' : LTy S.Base}
    {P P' Q Q' : CTy S.Base} (e₁ : L = L') (e₂ : M = M') (hL : L.toC = P) (hM : M.toC = Q)
    (hL' : L'.toC = P') (hM' : M'.toC = Q') {s : Cmp S Γ Δ P} {s' : Cmp S Γ' Δ' P'}
    {t : Cmp S Γ (some (.with_ P Q)) Q} {t' : Cmp S Γ' (some (.with_ P' Q')) Q'}
    (hs : CEqH U s s') (ht : CEqH U t t') :
    CEqH U (Cmp.fixAt hL hM s t) (Cmp.fixAt hL' hM' s' t') := by
  subst e₁; subst e₂
  obtain ⟨hs⟩ := hs
  obtain ⟨ht⟩ := ht
  exact ⟨CEq.fixAt_congr U _ _ hs ht⟩

theorem CEqH.proof_ssubst {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {P P' Q Q' : CTy S.Base}
    {u : Cmp S Γ (some P) Q} {u' : Cmp S Γ' (some P') Q'} {t : Cmp S Γ Δ P}
    {t' : Cmp S Γ' Δ' P'} (hu : CEqH U u u') (ht : CEqH U t t') :
    CEqH U (u.ssubst t) (u'.ssubst t') := by
  obtain ⟨hu⟩ := hu
  obtain ⟨ht⟩ := ht
  exact ⟨CEq.ssubst_congr hu ht⟩

end Hetero

theorem Stoup.proof_dc_dc : (Δ : Stoup S) → some (Stoup.dc Δ).dc = Stoup.dd Δ
  | none => rfl
  | some P => congrArg some (CTy.dc_dc P)

@[local simp] theorem Cmp.proof_hat_some {Γ : Ctx S} {P Q : CTy S.Base} (t : Cmp S Γ (some P) Q) :
    t.hat = t := rfl

@[local simp] theorem Cmp.proof_hat_none {Γ : Ctx S} {Q : CTy S.Base} (t : Cmp S Γ none Q) :
    t.hat = .letstar .stoup t := rfl

section Hat

variable {U : Side S}

theorem CEq.proof_letstar_stoup_of {Γ : Ctx S} {Q : CTy S.Base} {e : Cmp S Γ (some .one) Q}
    {t : Cmp S Γ none Q} (h : CEq U (e.ssubst .star) t) : CEq U e (.letstar .stoup t) :=
  (CEq.of_eq (Cmp.ssubst_stoup e).symm).trans
    ((CEq.one_eta .stoup e).symm.trans (.letstar_congr (.refl _) h))

theorem Cmp.proof_hat_star {Γ : Ctx S} :
    CEq U (Cmp.stoup : Cmp S Γ (some .one) .one) (Cmp.star : Cmp S Γ none .one).hat :=
  CEq.proof_letstar_stoup_of (.of_eq (Cmp.stoup_ssubst _))

theorem Cmp.proof_hat_let {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {A : VTy S.Base} (v : Val S Γ A)
    (t : Cmp S (A :: Γ) Δ Q) :
    CEq U (Cmp.let_ v t.hat) (Cmp.let_ v t).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.hat, Cmp.ssubst, Cmp.ren]
    exact .let_congr (.refl _) (.one_beta _)

theorem Cmp.proof_hat_letpair {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {A B : VTy S.Base}
    (v : Val S Γ (.prod A B)) (t : Cmp S (B :: A :: Γ) Δ Q) :
    CEq U (Cmp.letpair v t.hat) (Cmp.letpair v t).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.hat, Cmp.ssubst, Cmp.ren]
    exact .letpair_congr (.refl _) (.one_beta _)

theorem Cmp.proof_hat_case {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {A B : VTy S.Base}
    (v : Val S Γ (.sum A B)) (t₁ : Cmp S (A :: Γ) Δ Q) (t₂ : Cmp S (B :: Γ) Δ Q) :
    CEq U (Cmp.case v t₁.hat t₂.hat) (Cmp.case v t₁ t₂).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.hat, Cmp.ssubst, Cmp.ren]
    exact .case_congr (.refl _) (.one_beta _) (.one_beta _)

theorem Cmp.proof_hat_abort {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} (v : Val S Γ .zero) :
    CEq U (Cmp.abort (Δ := Stoup.dd Δ) (P := Q) v) (Cmp.abort (Δ := Δ) (P := Q) v).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.ssubst]
    exact .refl _

theorem Cmp.proof_hat_lapp {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {P : CTy S.Base}
    (v : Val S Γ (.lolli P Q)) (t : Cmp S Γ Δ P) :
    CEq U (Cmp.lapp v t.hat) (Cmp.lapp v t).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.hat, Cmp.ssubst]
    exact .lapp_congr (.refl _) (.one_beta _)

theorem Cmp.proof_hat_slet {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {P : CTy S.Base} (t : Cmp S Γ Δ P)
    (u : Cmp S Γ (some P) Q) :
    CEq U (Cmp.slet t.hat u) (Cmp.slet t u).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.hat, Cmp.ssubst]
    exact .slet_congr (.one_beta _) (.refl _)

theorem Cmp.proof_hat_letstar {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} (t : Cmp S Γ Δ .one)
    (u : Cmp S Γ none Q) :
    CEq U (Cmp.letstar t.hat u) (Cmp.letstar t u).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.hat, Cmp.ssubst]
    exact .letstar_congr (.one_beta _) (.refl _)

theorem Cmp.proof_hat_tens {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {A : VTy S.Base} (v : Val S Γ A)
    (t : Cmp S Γ Δ Q) :
    CEq U (Cmp.tens v t.hat) (Cmp.tens v t).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.hat, Cmp.ssubst]
    exact .tens_congr (.refl _) (.one_beta _)

theorem Cmp.proof_hat_lettens {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {A : VTy S.Base} {P : CTy S.Base}
    (t : Cmp S Γ Δ (.tensor A P)) (u : Cmp S (A :: Γ) (some P) Q) :
    CEq U (Cmp.lettens t.hat u) (Cmp.lettens t u).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.hat, Cmp.ssubst]
    exact .lettens_congr (.one_beta _) (.refl _)

theorem Cmp.proof_hat_lam {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {A : VTy S.Base}
    (t : Cmp S (A :: Γ) Δ Q) :
    CEq U (Cmp.lam t.hat) (Cmp.lam t).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.hat, Cmp.ssubst, Cmp.ren]
    exact .lam_congr (.one_beta _)

theorem Cmp.proof_hat_app {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {A : VTy S.Base}
    (t : Cmp S Γ Δ (.arr A Q)) (v : Val S Γ A) :
    CEq U (Cmp.app t.hat v) (Cmp.app t v).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.hat, Cmp.ssubst]
    exact .app_congr (.one_beta _) (.refl _)

theorem Cmp.proof_hat_pair {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {P : CTy S.Base} (t : Cmp S Γ Δ P)
    (u : Cmp S Γ Δ Q) :
    CEq U (Cmp.pair t.hat u.hat) (Cmp.pair t u).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.hat, Cmp.ssubst]
    exact .pair_congr (.one_beta _) (.one_beta _)

theorem Cmp.proof_hat_fst {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {P : CTy S.Base}
    (t : Cmp S Γ Δ (.with_ Q P)) :
    CEq U (Cmp.fst t.hat) (Cmp.fst t).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.hat, Cmp.ssubst]
    exact .fst_congr (.one_beta _)

theorem Cmp.proof_hat_snd {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {P : CTy S.Base}
    (t : Cmp S Γ Δ (.with_ P Q)) :
    CEq U (Cmp.snd t.hat) (Cmp.snd t).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.hat, Cmp.ssubst]
    exact .snd_congr (.one_beta _)

theorem Cmp.proof_hat_top {Γ : Ctx S} {Δ : Stoup S} :
    CEq U (Cmp.top : Cmp S Γ (Stoup.dd Δ) .top) (Cmp.top : Cmp S Γ Δ .top).hat :=
  .symm (.top_eta _)

theorem Cmp.proof_hat_inl {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {P : CTy S.Base} (t : Cmp S Γ Δ Q) :
    CEq U (Cmp.inl (Q := P) t.hat) (Cmp.inl (Q := P) t).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.hat, Cmp.ssubst]
    exact .inl_congr (.one_beta _)

theorem Cmp.proof_hat_inr {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {P : CTy S.Base} (t : Cmp S Γ Δ Q) :
    CEq U (Cmp.inr (P := P) t.hat) (Cmp.inr (P := P) t).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.hat, Cmp.ssubst]
    exact .inr_congr (.one_beta _)

theorem Cmp.proof_hat_match {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} {P P' : CTy S.Base}
    (t : Cmp S Γ Δ (.oplus P P')) (u₁ : Cmp S Γ (some P) Q) (u₂ : Cmp S Γ (some P') Q) :
    CEq U (Cmp.match_ t.hat u₁ u₂) (Cmp.match_ t u₁ u₂).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.hat, Cmp.ssubst]
    exact .match_congr (.one_beta _) (.refl _) (.refl _)

theorem Cmp.proof_hat_absurd {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base} (t : Cmp S Γ Δ .empty) :
    CEq U (Cmp.absurd (P := Q) t.hat) (Cmp.absurd (P := Q) t).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.hat, Cmp.ssubst]
    exact .absurd_congr (.one_beta _)

theorem Cmp.proof_hat_opl {Γ : Ctx S} {Δ : Stoup S} (f : S.EOp) (v : Val S Γ (ofTy (S.esrc f)))
    (t : Cmp S Γ Δ (.arr (ofTy (S.etrg f)) .ans)) :
    CEq U (Cmp.opl f v t.hat) (Cmp.opl f v t).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.hat, Cmp.ssubst]
    exact .opl_congr f (.refl _) (.one_beta _)

theorem Cmp.proof_hat_iter {Γ : Ctx S} {Δ : Stoup S} {S₁ S₂ : RTy S.Base} (s : Cmp S Γ Δ S₁.toC)
    (t : Cmp S Γ (some S₁.toC) (.oplus S₂.toC S₁.toC)) :
    CEq U (Cmp.iter (S₂ := S₂) s.hat t) (Cmp.iter (S₂ := S₂) s t).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.hat, Cmp.ssubst]
    exact .iter_congr (.one_beta _) (.refl _)

theorem Cmp.proof_hat_fix {Γ : Ctx S} {Δ : Stoup S} {L M : LTy S.Base} (s : Cmp S Γ Δ L.toC)
    (t : Cmp S Γ (some (.with_ L.toC M.toC)) M.toC) :
    CEq U (Cmp.fix (M := M) s.hat t) (Cmp.fix (M := M) s t).hat := by
  cases Δ with
  | some _ => exact .refl _
  | none =>
    refine CEq.proof_letstar_stoup_of ?_
    simp only [Cmp.hat, Cmp.ssubst]
    exact .fix_congr (.one_beta _) (.refl _)

end Hat

theorem Var.proof_dv_dv_heq : ∀ {Γ : Ctx S} {A : VTy S.Base} (x : Var Γ A), HEq x.dv.dv x
  | _ :: Γ, _, .z => Var.z_heq (Ctx.dv_dv Γ) (VTy.dv_dv _)
  | _ :: Γ, _, .s x => Var.s_heq (Ctx.dv_dv Γ) (VTy.dv_dv _) (VTy.dv_dv _) (Var.proof_dv_dv_heq x)

mutual
theorem Val.proof_dv_dv_veqH (U : Side S) : ∀ {Γ : Ctx S} {A : VTy S.Base} (v : Val S Γ A),
    VEqH U v.dv.dv v
  | _, _, .var x => VEqH.var (Ctx.dv_dv _) (VTy.dv_dv _) (Var.proof_dv_dv_heq x)
  | _, _, .unit => VEqH.unit (Ctx.dv_dv _)
  | _, _, .pair v w => VEqH.pair (Val.proof_dv_dv_veqH U v) (Val.proof_dv_dv_veqH U w)
  | _, _, .pop p v => by
    have h1 : (Val.pop p v).dv.dv =
        Val.popAt p (VTy.dv_dv _).symm (VTy.dv_dv _).symm v.dv.dv := by
      simp only [Val.dv_pop, Val.dv_popAt]
    rw [h1]
    exact VEqH.proof_popAt p _ _ rfl rfl (Val.proof_dv_dv_veqH U v)
  | _, _, .inl v => VEqH.inl (VTy.dv_dv _) (Val.proof_dv_dv_veqH U v)
  | _, _, .inr v => VEqH.inr (VTy.dv_dv _) (Val.proof_dv_dv_veqH U v)
  -- `(λ°k. tᶜ)ᵛ ≡ λ°k. tᶜᶜ = λ°k. t[k/z]`
  | _, _, .llam t => VEqH.llam (Cmp.proof_dc_dc_ceqH U t)
  | _, _, .let_ v w => VEqH.let_ (Val.proof_dv_dv_veqH U v) (Val.proof_dv_dv_veqH U w)
  | _, _, .letpair v w => VEqH.letpair (Val.proof_dv_dv_veqH U v) (Val.proof_dv_dv_veqH U w)
  | _, _, .case v w w' =>
    VEqH.proof_case (Val.proof_dv_dv_veqH U v) (Val.proof_dv_dv_veqH U w) (Val.proof_dv_dv_veqH U w')
  | _, _, .abort v => VEqH.proof_abort (VTy.dv_dv _) (Val.proof_dv_dv_veqH U v)
theorem Cmp.proof_dc_dc_ceqH (U : Side S) : ∀ {Γ : Ctx S} {Δ : Stoup S} {Q : CTy S.Base}
    (t : Cmp S Γ Δ Q), CEqH U t.dc.dc t.hat
  | _, _, _, .let_ v t =>
    (CEqH.proof_let_ (Val.proof_dv_dv_veqH U v) (Cmp.proof_dc_dc_ceqH U t)).trans_right (Cmp.proof_hat_let v t)
  | _, _, _, .letpair v t =>
    (CEqH.proof_letpair (Val.proof_dv_dv_veqH U v) (Cmp.proof_dc_dc_ceqH U t)).trans_right (Cmp.proof_hat_letpair v t)
  | _, _, _, .case v t u =>
    (CEqH.proof_case (Val.proof_dv_dv_veqH U v) (Cmp.proof_dc_dc_ceqH U t) (Cmp.proof_dc_dc_ceqH U u)).trans_right
      (Cmp.proof_hat_case v t u)
  | _, _, _, .abort v =>
    (CEqH.proof_abort (Stoup.proof_dc_dc _) (CTy.dc_dc _) (Val.proof_dv_dv_veqH U v)).trans_right (Cmp.proof_hat_abort v)
  -- `zᶜᶜ ≡ kᶜ ≡ k`
  | _, _, _, .stoup => CEqH.proof_stoup (Ctx.dv_dv _) (CTy.dc_dc _)
  -- `(vᵛ[k])ᶜ[t̂₁/k] ≡ (vᵛᵛ[k])[t̂₁/k]`
  | _, _, _, .lapp v t => by
    have h1 : CEq U (Cmp.lapp v t).dc.dc (Cmp.lapp v.dv.dv t.dc.dc) := by
      simp only [Cmp.dc_lapp]
      refine (CEq.dc_ssubst U _ _).trans (.of_eq ?_)
      simp only [Cmp.dc_lapp, Cmp.dc_stoup, Cmp.stoup_ssubst, Cmp.ssubst]
    exact .of_ceq_left h1 ((CEqH.proof_lapp (Val.proof_dv_dv_veqH U v) (Cmp.proof_dc_dc_ceqH U t)).trans_right
      (Cmp.proof_hat_lapp v t))
  -- `(let k' = uᶜ; t₁ᶜ[k'/k])ᶜ ≡ let k'' = t₁ᶜᶜ; uᶜᶜ[k''/k]`
  | _, _, _, .slet t u =>
    (CEqH.proof_slet (Cmp.proof_dc_dc_ceqH U t) (Cmp.proof_dc_dc_ceqH U u)).trans_right (Cmp.proof_hat_slet t u)
  -- `∗ᶜᶜ ≡ kᶜ ≡ k`, and `k = let ∗ = k; ∗`
  | _, _, _, .star => (CEqH.proof_stoup (Ctx.dv_dv _) rfl).trans_right Cmp.proof_hat_star
  -- `uᶜᶜ[t̂₁/k] = (let ∗ = k; u)[t̂₁/k] ≡ let ∗ = t̂₁; u`
  | _, _, _, .letstar t u => by
    have h1 : CEq U (Cmp.letstar t u).dc.dc (u.dc.dc.ssubst t.dc.dc) := by
      simp only [Cmp.dc_letstar]
      exact CEq.dc_ssubst U _ _
    refine .of_ceq_left h1 ((CEqH.proof_ssubst (Cmp.proof_dc_dc_ceqH U u) (Cmp.proof_dc_dc_ceqH U t)).trans_right ?_)
    refine .trans (.of_eq ?_) (Cmp.proof_hat_letstar t u)
    simp only [Cmp.proof_hat_none, Cmp.ssubst]
  -- `(k(vᵛ))ᶜ[t̂₁/k] ≡ (F vᵛᵛ ⊗ k)[t̂₁/k]`
  | _, _, _, .tens v t => by
    have h1 : CEq U (Cmp.tens v t).dc.dc (Cmp.tens v.dv.dv t.dc.dc) := by
      simp only [Cmp.dc_tens]
      refine (CEq.dc_ssubst U _ _).trans (.of_eq ?_)
      simp only [Cmp.dc_app, Cmp.dc_stoup, Cmp.stoup_ssubst, Cmp.ssubst]
    exact .of_ceq_left h1 ((CEqH.proof_tens (Val.proof_dv_dv_veqH U v) (Cmp.proof_dc_dc_ceqH U t)).trans_right
      (Cmp.proof_hat_tens v t))
  -- `(λx. uᶜ)ᶜ[t̂₁/k] ≡ (let F x ⊗ k' = k; uᶜᶜ[k'/k])[t̂₁/k]`
  | _, _, _, .lettens t u => by
    have h1 : CEq U (Cmp.lettens t u).dc.dc (Cmp.lettens t.dc.dc u.dc.dc) := by
      simp only [Cmp.dc_lettens]
      refine (CEq.dc_ssubst U _ _).trans (.of_eq ?_)
      simp only [Cmp.dc_lam, Cmp.ssubst]
    exact .of_ceq_left h1 ((CEqH.proof_lettens (Cmp.proof_dc_dc_ceqH U t) (Cmp.proof_dc_dc_ceqH U u)).trans_right
      (Cmp.proof_hat_lettens t u))
  -- `(let F x ⊗ k' = k; t₁ᶜ[k'/k])ᶜ ≡ k[λx. t₁ᶜᶜ/k]`
  | _, _, _, .lam t => by
    have h1 : (Cmp.lam t).dc.dc = Cmp.lam t.dc.dc := by
      simp only [Cmp.dc_lam, Cmp.dc_lettens, Cmp.dc_stoup, Cmp.stoup_ssubst]
    rw [h1]
    exact (CEqH.proof_lam (Cmp.proof_dc_dc_ceqH U t)).trans_right (Cmp.proof_hat_lam t)
  -- `(F vᵛ ⊗ k)ᶜ[t̂₁/k] ≡ (k(vᵛᵛ))[t̂₁/k]`
  | _, _, _, .app t v => by
    have h1 : CEq U (Cmp.app t v).dc.dc (Cmp.app t.dc.dc v.dv.dv) := by
      simp only [Cmp.dc_app]
      refine (CEq.dc_ssubst U _ _).trans (.of_eq ?_)
      simp only [Cmp.dc_tens, Cmp.dc_stoup, Cmp.stoup_ssubst, Cmp.ssubst]
    exact .of_ceq_left h1 ((CEqH.proof_app (Cmp.proof_dc_dc_ceqH U t) (Val.proof_dv_dv_veqH U v)).trans_right
      (Cmp.proof_hat_app t v))
  -- `(match k {inl k₁. t₁ᶜ[k₁/k]; inr k₂. t₂ᶜ[k₂/k]})ᶜ ≡ k[⟨t₁ᶜᶜ, t₂ᶜᶜ⟩/k]`
  | _, _, _, .pair t u => by
    have h1 : (Cmp.pair t u).dc.dc = Cmp.pair t.dc.dc u.dc.dc := by
      simp only [Cmp.dc_pair, Cmp.dc_match, Cmp.dc_stoup, Cmp.stoup_ssubst]
    rw [h1]
    exact (CEqH.proof_pair (Cmp.proof_dc_dc_ceqH U t) (Cmp.proof_dc_dc_ceqH U u)).trans_right (Cmp.proof_hat_pair t u)
  -- `(inl k)ᶜ[t̂₁/k] ≡ (fst k)[t̂₁/k]`
  | _, _, _, .fst t => by
    have h1 : CEq U (Cmp.fst t).dc.dc (Cmp.fst t.dc.dc) := by
      simp only [Cmp.dc_fst]
      refine (CEq.dc_ssubst U _ _).trans (.of_eq ?_)
      simp only [Cmp.dc_inl, Cmp.dc_stoup, Cmp.stoup_ssubst, Cmp.ssubst]
    exact .of_ceq_left h1 ((CEqH.proof_fst (Cmp.proof_dc_dc_ceqH U t)).trans_right (Cmp.proof_hat_fst t))
  | _, _, _, .snd t => by
    have h1 : CEq U (Cmp.snd t).dc.dc (Cmp.snd t.dc.dc) := by
      simp only [Cmp.dc_snd]
      refine (CEq.dc_ssubst U _ _).trans (.of_eq ?_)
      simp only [Cmp.dc_inr, Cmp.dc_stoup, Cmp.stoup_ssubst, Cmp.ssubst]
    exact .of_ceq_left h1 ((CEqH.proof_snd (Cmp.proof_dc_dc_ceqH U t)).trans_right (Cmp.proof_hat_snd t))
  -- `(absurd k)ᶜ ≡ k[⟨⟩/k] ≡ ⟨⟩`
  | Γ, Δ, _, .top => by
    have h1 : (Cmp.top : Cmp S Γ Δ .top).dc.dc = Cmp.top := by
      simp only [Cmp.dc_top, Cmp.dc_absurd, Cmp.dc_stoup, Cmp.stoup_ssubst]
    rw [h1]
    exact (CEqH.proof_top (Ctx.dv_dv _) (Stoup.proof_dc_dc _)).trans_right Cmp.proof_hat_top
  | _, _, _, .inl (Q := Q) t => by
    have h1 : CEq U (Cmp.inl (Q := Q) t).dc.dc (Cmp.inl (Q := Q.dc.dc) t.dc.dc) := by
      simp only [Cmp.dc_inl]
      refine (CEq.dc_ssubst U _ _).trans (.of_eq ?_)
      simp only [Cmp.dc_fst, Cmp.dc_stoup, Cmp.stoup_ssubst, Cmp.ssubst]
    exact .of_ceq_left h1 ((CEqH.proof_inl (CTy.dc_dc _) (Cmp.proof_dc_dc_ceqH U t)).trans_right
      (Cmp.proof_hat_inl t))
  | _, _, _, .inr (P := P) t => by
    have h1 : CEq U (Cmp.inr (P := P) t).dc.dc (Cmp.inr (P := P.dc.dc) t.dc.dc) := by
      simp only [Cmp.dc_inr]
      refine (CEq.dc_ssubst U _ _).trans (.of_eq ?_)
      simp only [Cmp.dc_snd, Cmp.dc_stoup, Cmp.stoup_ssubst, Cmp.ssubst]
    exact .of_ceq_left h1 ((CEqH.proof_inr (CTy.dc_dc _) (Cmp.proof_dc_dc_ceqH U t)).trans_right
      (Cmp.proof_hat_inr t))
  -- `⟨u₁ᶜ, u₂ᶜ⟩ᶜ[t̂₁/k] = match t̂₁ {inl k₁. u₁[k₁/z₁]; inr k₂. u₂[k₂/z₂]}`
  | _, _, _, .match_ t u₁ u₂ => by
    have h1 : CEq U (Cmp.match_ t u₁ u₂).dc.dc (Cmp.match_ t.dc.dc u₁.dc.dc u₂.dc.dc) := by
      simp only [Cmp.dc_match]
      refine (CEq.dc_ssubst U _ _).trans (.of_eq ?_)
      simp only [Cmp.dc_pair, Cmp.ssubst]
    exact .of_ceq_left h1 ((CEqH.proof_match_ (Cmp.proof_dc_dc_ceqH U t) (Cmp.proof_dc_dc_ceqH U u₁)
      (Cmp.proof_dc_dc_ceqH U u₂)).trans_right (Cmp.proof_hat_match t u₁ u₂))
  -- `⟨⟩ᶜ[t̂₁/k] ≡ absurd t̂₁`
  | _, _, _, .absurd (P := P) t => by
    have h1 : CEq U (Cmp.absurd (P := P) t).dc.dc (Cmp.absurd (P := P.dc.dc) t.dc.dc) := by
      simp only [Cmp.dc_absurd]
      refine (CEq.dc_ssubst U _ _).trans (.of_eq ?_)
      simp only [Cmp.dc_top, Cmp.ssubst]
    exact .of_ceq_left h1 ((CEqH.proof_absurd (CTy.dc_dc _) (Cmp.proof_dc_dc_ceqH U t)).trans_right
      (Cmp.proof_hat_absurd t))
  -- `(f(vᵛ; k))ᶜ ≡ k[(let ∗ = k; f(vᵛᵛ))/k] = let ∗ = k; f(v)`
  | _, _, _, .opd f v => by
    have h1 : (Cmp.opd f v).dc.dc =
        Cmp.letstar .stoup (Cmp.opdAt f (VTy.dv_dv _).symm (VTy.dv_dv _).symm v.dv.dv) := by
      simp only [Cmp.dc_opd, Cmp.dc_oplAt, Cmp.dc_stoup, Cmp.stoup_ssubst]
    rw [h1]
    exact CEqH.proof_letstar (CEqH.proof_stoup (Ctx.dv_dv _) rfl)
      (CEqH.proof_opdAt f _ _ rfl rfl (Val.proof_dv_dv_veqH U v))
  -- `(let ∗ = k; f(vᵛ))ᶜ[t̂₁/k] ≡ f(vᵛᵛ; k)[t̂₁/k]`
  | _, _, _, .opl f v t => by
    have h1 : CEq U (Cmp.opl f v t).dc.dc
        (Cmp.oplAt f (VTy.dv_dv _).symm (VTy.dv_dv _).symm v.dv.dv t.dc.dc) := by
      simp only [Cmp.dc_opl]
      refine (CEq.dc_ssubst U _ _).trans (.of_eq ?_)
      simp only [Cmp.dc_letstar, Cmp.dc_stoup, Cmp.stoup_ssubst, Cmp.dc_opdAt, Cmp.oplAt_ssubst]
    exact .of_ceq_left h1 ((CEqH.proof_oplAt f _ _ rfl rfl (Val.proof_dv_dv_veqH U v)
      (Cmp.proof_dc_dc_ceqH U t)).trans_right (Cmp.proof_hat_opl f v t))
  -- `(fix k (k'. tᶜ[k'/k]))ᶜ[ŝ/k] ≡ iter ŝ (z. tᶜᶜ[z/k])`
  | _, _, _, .iter (S₁ := S₁) (S₂ := S₂) s t => by
    have h1 : CEq U (Cmp.iter s t).dc.dc
        (Cmp.iterAt (S₁ := S₁.dl.dr) (S₂ := S₂.dl.dr)
          ((LTy.dr_toC _).trans (congrArg CTy.dc (RTy.dl_toC _)))
          ((LTy.dr_toC _).trans (congrArg CTy.dc (RTy.dl_toC _))) s.dc.dc t.dc.dc) := by
      simp only [Cmp.dc_iter]
      refine (CEq.dc_ssubst U _ _).trans (.of_eq ?_)
      simp only [Cmp.dc_fixAt, Cmp.dc_stoup, Cmp.stoup_ssubst, Cmp.iterAt_ssubst]
    exact .of_ceq_left h1 ((CEqH.proof_iterAt (RTy.dl_dr _) (RTy.dl_dr _) _ _ rfl rfl
      (Cmp.proof_dc_dc_ceqH U s) (Cmp.proof_dc_dc_ceqH U t)).trans_right (Cmp.proof_hat_iter s t))
  -- `(iter k (z. tᶜ[z/k]))ᶜ[ŝ/k] ≡ fix ŝ (k'. tᶜᶜ[k'/k])`
  | _, _, _, .fix (L := L) (M := M) s t => by
    have h1 : CEq U (Cmp.fix s t).dc.dc
        (Cmp.fixAt (L := L.dr.dl) (M := M.dr.dl)
          ((RTy.dl_toC _).trans (congrArg CTy.dc (LTy.dr_toC _)))
          ((RTy.dl_toC _).trans (congrArg CTy.dc (LTy.dr_toC _))) s.dc.dc t.dc.dc) := by
      simp only [Cmp.dc_fix]
      refine (CEq.dc_ssubst U _ _).trans (.of_eq ?_)
      simp only [Cmp.dc_iterAt, Cmp.dc_stoup, Cmp.stoup_ssubst, Cmp.fixAt_ssubst]
    exact .of_ceq_left h1 ((CEqH.proof_fixAt (LTy.dr_dl _) (LTy.dr_dl _) _ _ rfl rfl
      (Cmp.proof_dc_dc_ceqH U s) (Cmp.proof_dc_dc_ceqH U t)).trans_right (Cmp.proof_hat_fix s t))
end

theorem CEq.proof_dc_dc_stoup (U : Side S) {Γ : Ctx S} {P Q : CTy S.Base} (t : Cmp S Γ (some P) Q) :
    CEq U (t.dc.dc.cast (Ctx.dv_dv Γ) (congrArg some (CTy.dc_dc P)) (CTy.dc_dc Q)) t :=
  (CEqH.iff_cast _ _ _).1 (Cmp.proof_dc_dc_ceqH U t)

theorem CEq.proof_dc_dc_empty (U : Side S) {Γ : Ctx S} {Q : CTy S.Base} (t : Cmp S Γ none Q) :
    CEq U (t.dc.dc.cast (Ctx.dv_dv Γ) rfl (CTy.dc_dc Q)) (.letstar .stoup t) :=
  (CEqH.iff_cast _ _ _).1 (Cmp.proof_dc_dc_ceqH U t)

theorem CEq.proof_dc_dc_star (U : Side S) {Γ : Ctx S} {Q : CTy S.Base} (t : Cmp S Γ none Q) :
    CEq U ((t.dc.dc.cast (Ctx.dv_dv Γ) rfl (CTy.dc_dc Q)).ssubst .star) t :=
  (CEq.ssubst_left (CEq.proof_dc_dc_empty U t) .star).trans
    ((CEq.of_eq (by simp only [Cmp.ssubst])).trans (CEq.one_beta t))

theorem CEq.proof_of_dc {U U' : Side S} (hU' : U'.Dual U) {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base}
    {t t' : Cmp S Γ Δ P} (h : CEq U' t.dc t'.dc) : CEq U t t' := by
  have h2 := CEq.dc hU' h
  cases Δ with
  | some _ =>
    exact (CEq.proof_dc_dc_stoup U t).symm.trans ((CEq.cast U _ _ _ h2).trans (CEq.proof_dc_dc_stoup U t'))
  | none =>
    exact (CEq.proof_dc_dc_star U t).symm.trans
      ((CEq.ssubst_left (CEq.cast U _ _ _ h2) _).trans (CEq.proof_dc_dc_star U t'))

end EEC

end SSA
