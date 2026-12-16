module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Assn.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Assn.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

namespace AssnD16

variable {I : ModelD16 𝔸 S W} {Γ : Ctx S}

@[local ext]
theorem proof_ext {P Q : AssnD16 I Γ} (h : ∀ γ, P.sat γ = Q.sat γ) : P = Q := by
  cases P
  cases Q
  congr
  funext γ
  exact h γ

theorem proof_fam_smul {A : S.Ty} (P : AssnD16 I (A :: Γ)) (π : FinPerm 𝔸) (γ : I.env Γ) :
    π • P.fam γ = P.fam (π • γ) := by
  ext a : 2
  rw [Fam.smul_sat]
  show π • P.sat (γ, π⁻¹ • a) = P.sat (π • γ, a)
  rw [← P.sat_smul]
  show P.sat (π • γ, π • π⁻¹ • a) = _
  rw [smul_inv_smul]

end AssnD16

namespace LTyRD16

variable {I : ModelD16 𝔸 S W} {Γ : Ctx S}

theorem proof_fx_smul (π : FinPerm 𝔸) : {l : S.LTy} → (L : LTyRD16 I Γ l) → (e : I.lab l) →
    L.fx (π • e) = L.fx e
  | _, .arr _ _ _, _ => rfl
  | _, .prod L _, .inl e => proof_fx_smul π L e
  | _, .prod _ M, .inr e => proof_fx_smul π M e
  | _, .top, e => e.elim

theorem proof_at_smul_mem (π : FinPerm 𝔸) : {l : S.LTy} → (L : LTyRD16 I Γ l) → (γ : I.env Γ) →
    (e : I.lab l) → (w : W) → w ∈ L.at γ e → π • w ∈ L.at (π • γ) (π • e)
  | _, .arr _ P _, γ, a, w, h => P.smul_mem π (γ, a) w h
  | _, .prod L _, γ, .inl e, w, h => proof_at_smul_mem π L γ e w h
  | _, .prod _ M, γ, .inr e, w, h => proof_at_smul_mem π M γ e w h
  | _, .top, _, e, _, _ => e.elim

theorem proof_at_map {Δ : Ctx S} (f : I.env Δ → I.env Γ)
    (hf : ∀ (π : FinPerm 𝔸) δ, f (π • δ) = π • f δ) : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    (δ : I.env Δ) → (e : I.lab l) → (L.map f hf).at δ e = L.at (f δ) e
  | _, .arr _ _ _, _, _ => rfl
  | _, .prod L _, δ, .inl e => proof_at_map f hf L δ e
  | _, .prod _ M, δ, .inr e => proof_at_map f hf M δ e
  | _, .top, _, e => e.elim

theorem proof_fx_map {Δ : Ctx S} (f : I.env Δ → I.env Γ)
    (hf : ∀ (π : FinPerm 𝔸) δ, f (π • δ) = π • f δ) : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    (L.map f hf).fx = L.fx
  | _, .arr _ _ _ => funext fun _ => rfl
  | _, .prod L M => by
      funext e
      cases e with
      | inl e => exact congrFun (proof_fx_map f hf L) e
      | inr e => exact congrFun (proof_fx_map f hf M) e
  | _, .top => funext fun e => e.elim

theorem proof_post_wk {A : S.Ty} {l : S.LTy} (L : LTyRD16 I Γ l) (γ : I.env (A :: Γ)) :
    (L.wk (A := A)).post γ = L.post γ.1 := by
  ext q
  show q.2 ∈ (L.map _ _).at γ q.1 ↔ _
  rw [proof_at_map]
  rfl

theorem proof_at_ex {A : S.Ty} : {l : S.LTy} → (L : LTyRD16 I (A :: Γ) l) → (γ : I.env Γ) →
    (e : I.lab l) → L.ex.at γ e = {w | ∃ a : I.ty A, w ∈ L.at (γ, a) e}
  | _, .arr _ _ _, _, _ => rfl
  | _, .prod L _, γ, .inl e => proof_at_ex L γ e
  | _, .prod _ M, γ, .inr e => proof_at_ex M γ e
  | _, .top, _, e => e.elim

theorem proof_fx_ex {A : S.Ty} : {l : S.LTy} → (L : LTyRD16 I (A :: Γ) l) → L.ex.fx = L.fx
  | _, .arr _ _ _ => funext fun _ => rfl
  | _, .prod L M => by
      funext e
      cases e with
      | inl e => exact congrFun (proof_fx_ex L) e
      | inr e => exact congrFun (proof_fx_ex M) e
  | _, .top => funext fun e => e.elim

theorem proof_at_star : {l : S.LTy} → (L : LTyRD16 I Γ l) → (F : AssnD16 I Γ) → (γ : I.env Γ) →
    (e : I.lab l) → (L.star F).at γ e = SepAlg.star (L.at γ e) (F.sat γ)
  | _, .arr _ _ _, _, _, _ => rfl
  | _, .prod L _, F, γ, .inl e => proof_at_star L F γ e
  | _, .prod _ M, F, γ, .inr e => proof_at_star M F γ e
  | _, .top, _, _, e => e.elim

theorem proof_at_and : {l : S.LTy} → (L : LTyRD16 I Γ l) → (F : AssnD16 I Γ) → (γ : I.env Γ) →
    (e : I.lab l) → (L.and F).at γ e = L.at γ e ∩ F.sat γ
  | _, .arr _ _ _, _, _, _ => rfl
  | _, .prod L _, F, γ, .inl e => proof_at_and L F γ e
  | _, .prod _ M, F, γ, .inr e => proof_at_and M F γ e
  | _, .top, _, _, e => e.elim

theorem proof_at_meet : {l : S.LTy} → (L M : LTyRD16 I Γ l) → (γ : I.env Γ) →
    (e : I.lab l) → (L.meet M).at γ e = L.at γ e ∪ M.at γ e
  | _, .arr _ _ _, .arr _ _ _, _, _ => rfl
  | _, .prod L _, .prod L' _, γ, .inl e => proof_at_meet L L' γ e
  | _, .prod _ M, .prod _ M', γ, .inr e => proof_at_meet M M' γ e
  | _, .top, .top, _, e => e.elim

theorem proof_at_seq : {l : S.LTy} → (L : LTyRD16 I Γ l) → (δ : Fx) → (γ : I.env Γ) → (e : I.lab l) →
    (L.seq δ).at γ e = L.at γ e
  | _, .arr _ _ _, _, _, _ => rfl
  | _, .prod L _, δ, γ, .inl e => proof_at_seq L δ γ e
  | _, .prod _ M, δ, γ, .inr e => proof_at_seq M δ γ e
  | _, .top, _, _, e => e.elim

theorem proof_at_set : {l : S.LTy} → (L : LTyRD16 I Γ l) → (δ : Fx) → (γ : I.env Γ) → (e : I.lab l) →
    (L.set δ).at γ e = L.at γ e
  | _, .arr _ _ _, _, _, _ => rfl
  | _, .prod L _, δ, γ, .inl e => proof_at_set L δ γ e
  | _, .prod _ M, δ, γ, .inr e => proof_at_set M δ γ e
  | _, .top, _, _, e => e.elim

theorem proof_fx_star : {l : S.LTy} → (L : LTyRD16 I Γ l) → (F : AssnD16 I Γ) → (L.star F).fx = L.fx
  | _, .arr _ _ _, _ => funext fun _ => rfl
  | _, .prod L M, F => by
      funext e
      cases e with
      | inl e => exact congrFun (proof_fx_star L F) e
      | inr e => exact congrFun (proof_fx_star M F) e
  | _, .top, _ => funext fun e => e.elim

theorem proof_fx_and : {l : S.LTy} → (L : LTyRD16 I Γ l) → (F : AssnD16 I Γ) → (L.and F).fx = L.fx
  | _, .arr _ _ _, _ => funext fun _ => rfl
  | _, .prod L M, F => by
      funext e
      cases e with
      | inl e => exact congrFun (proof_fx_and L F) e
      | inr e => exact congrFun (proof_fx_and M F) e
  | _, .top, _ => funext fun e => e.elim

theorem proof_fx_meet : {l : S.LTy} → (L M : LTyRD16 I Γ l) → (e : I.lab l) →
    (L.meet M).fx e = (L.fx e).both (M.fx e)
  | _, .arr _ _ _, .arr _ _ _, _ => rfl
  | _, .prod L _, .prod L' _, .inl e => proof_fx_meet L L' e
  | _, .prod _ M, .prod _ M', .inr e => proof_fx_meet M M' e
  | _, .top, .top, e => e.elim

theorem proof_fx_seq : {l : S.LTy} → (L : LTyRD16 I Γ l) → (δ : Fx) →
    (L.seq δ).fx = fun e => (L.fx e).both δ
  | _, .arr _ _ _, _ => funext fun _ => rfl
  | _, .prod L M, δ => by
      funext e
      cases e with
      | inl e => exact congrFun (proof_fx_seq L δ) e
      | inr e => exact congrFun (proof_fx_seq M δ) e
  | _, .top, _ => funext fun e => e.elim

theorem proof_fx_set : {l : S.LTy} → (L : LTyRD16 I Γ l) → (δ : Fx) → (L.set δ).fx = fun _ => δ
  | _, .arr _ _ _, _ => funext fun _ => rfl
  | _, .prod L M, δ => by
      funext e
      cases e with
      | inl e => exact congrFun (proof_fx_set L δ) e
      | inr e => exact congrFun (proof_fx_set M δ) e
  | _, .top, _ => funext fun e => e.elim

theorem proof_set_star : {l : S.LTy} → (L : LTyRD16 I Γ l) → (F : AssnD16 I Γ) → (δ : Fx) →
    (L.star F).set δ = (L.set δ).star F
  | _, .arr _ _ _, _, _ => rfl
  | _, .prod L M, F, δ => by
      show LTyRD16.prod ((L.star F).set δ) ((M.star F).set δ) =
        LTyRD16.prod ((L.set δ).star F) ((M.set δ).star F)
      rw [proof_set_star L, proof_set_star M]
  | _, .top, _, _ => rfl

theorem proof_set_seq : {l : S.LTy} → (L : LTyRD16 I Γ l) → (δ δ' : Fx) → (L.seq δ).set δ' = L.set δ'
  | _, .arr _ _ _, _, _ => rfl
  | _, .prod L M, δ, δ' => by
      show LTyRD16.prod ((L.seq δ).set δ') ((M.seq δ).set δ') = LTyRD16.prod (L.set δ') (M.set δ')
      rw [proof_set_seq L, proof_set_seq M]
  | _, .top, _, _ => rfl

theorem proof_set_set : {l : S.LTy} → (L : LTyRD16 I Γ l) → (δ δ' : Fx) → (L.set δ).set δ' = L.set δ'
  | _, .arr _ _ _, _, _ => rfl
  | _, .prod L M, δ, δ' => by
      show LTyRD16.prod ((L.set δ).set δ') ((M.set δ).set δ') = LTyRD16.prod (L.set δ') (M.set δ')
      rw [proof_set_set L, proof_set_set M]
  | _, .top, _, _ => rfl

theorem proof_post_star {l : S.LTy} (L : LTyRD16 I Γ l) (F : AssnD16 I Γ) (γ : I.env Γ) :
    (L.star F).post γ = SepAlg.starPost (L.post γ) (F.sat γ) := by
  ext q
  show q.2 ∈ (L.star F).at γ q.1 ↔ _
  rw [proof_at_star]
  rfl

theorem proof_post_seq {l : S.LTy} (L : LTyRD16 I Γ l) (δ : Fx) (γ : I.env Γ) :
    (L.seq δ).post γ = L.post γ := by
  ext q
  show q.2 ∈ (L.seq δ).at γ q.1 ↔ _
  rw [proof_at_seq]
  rfl

theorem proof_post_set {l : S.LTy} (L : LTyRD16 I Γ l) (δ : Fx) (γ : I.env Γ) :
    (L.set δ).post γ = L.post γ := by
  ext q
  show q.2 ∈ (L.set δ).at γ q.1 ↔ _
  rw [proof_at_set]
  rfl

end LTyRD16

end Ref

end SSA
