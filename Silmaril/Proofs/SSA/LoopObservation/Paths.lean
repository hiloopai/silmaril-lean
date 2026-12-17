module

public import Silmaril.SSA.LoopObservation.Defs

/-! Pure paths of Neel Krishnaswami's annotated syntax preserve the
entire input part, including its obligation, at the chosen exit. -/

@[expose] public section

namespace SSA.LoopRetraction.Proofs

open Designated Designated.Ref SepAlg
open Observation (Arg)
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}
  {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l k : S.LTy} {P : S.CTy}
  {E : CEffAlg T} {Ax : CAx T} {Sg : Specified.Ref.OpSpecs T}

/-- No action, observation, thread step or recursive feedback. -/
def Jumps : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} →
    CTm T Γ ξ l P → I.env Γ → Arg I P → I.lab l → Prop
  | _, _, _, _, .stoup, _, x, y => x = y
  | _, _, _, _, .fst t, γ, x, y => Jumps t γ (.inl x) y
  | _, _, _, _, .snd t, γ, x, y => Jumps t γ (.inr x) y
  | _, _, _, _, .pair t u, γ, x, y =>
      Sum.elim (fun a => Jumps t γ a y) (fun b => Jumps u γ b y) x
  | _, _, _, _, .lam r, γ, x, y => Jumps r (γ,x) () y
  | _, _, _, _, .app t v, γ, _, y => Jumps t γ (I.val v.lg γ) y
  | _, _, _, _, .let_ v r, γ, _, y => Jumps r (γ,I.val v.lg γ) () y
  | _, _, _, _, .letpair v r, γ, _, y =>
      Jumps r ((γ,(I.val v.lg γ).1),(I.val v.lg γ).2) () y
  | _, _, _, _, .case v r s, γ, _, y =>
      Sum.elim (fun a => Jumps r (γ,a) () y) (fun b => Jumps s (γ,b) () y) (I.val v.lg γ)
  | _, _, _, _, .slet t u, γ, x, y => ∃ z, Jumps u γ x z ∧ Jumps t γ z y
  | _, _, _, _, _, _, _, _ => False

private theorem ren (t : CTm T Γ ξ l P) (ρ : MRen ξ ζ) (δ : I.env Δ) (x : Arg I P) (y : I.lab l) :
    Jumps (t.ren ρ) δ x y ↔ Jumps t (I.renEnv ρ.all δ) x y := by
  induction t generalizing Δ <;> try rfl
  case fst ih => exact ih _ _ _ _
  case snd ih => exact ih _ _ _ _
  case pair ht hu => cases x <;> first | exact ht _ _ _ _ | exact hu _ _ _ _
  case lam ih => simp only [CTm.ren, Jumps, ih, MRen.liftC, I.renEnv_lift]
  case app ih => simp only [CTm.ren, Jumps, ih, Tm.lg_ren, I.val_ren]
  case let_ ih => simp only [CTm.ren, Jumps, ih, Tm.lg_ren, I.val_ren, MRen.liftC, I.renEnv_lift]
  case letpair ih => simp only [CTm.ren, Jumps, ih, Tm.lg_ren, I.val_ren, MRen.liftC, I.renEnv_lift]
  case case hr hs => simp only [CTm.ren, Jumps, hr, hs, Tm.lg_ren, I.val_ren, MRen.liftC, I.renEnv_lift]
  case slet ht hu => simp only [CTm.ren, Jumps, ht, hu]

theorem wkG (t : CTm T Γ ξ l P) {V : S.Ty} (γ : I.env Γ) (a : I.ty V) (x : Arg I P) (y : I.lab l) :
    Jumps (t.wkG (A := V)) (γ,a) x y ↔ Jumps t γ x y := by
  rw [CTm.wkG, ren, MRen.wkG, I.renEnv_wk]

def Preserves : CJudg T E → Prop
  | .reg _ L r Q _ => ∀ γ y, Jumps r γ () y → Q.sat γ ⊆ L.at γ y
  | .lab _ L t M => ∀ γ x y, Jumps t γ x y → M.at γ x ⊆ L.at γ y
  | _ => True

set_option maxHeartbeats 900000 in
theorem preserves {j : CJudg T E} (d : Lockset.Ref.CDer Sg E Ax j) : Preserves j := by
  induction d <;> try exact trivial
  all_goals try assumption
  case stoup => rintro γ x _ rfl w hw; exact hw
  case fst ih => exact fun γ x y => ih γ (.inl x) y
  case snd ih => exact fun γ x y => ih γ (.inr x) y
  case pair ht hu =>
    intro γ x y
    cases x with
    | inl a => exact ht γ a y
    | inr a => exact hu γ a y
  case lam ih =>
    intro γ x y hs w hw
    have h := ih (γ,x) y hs hw
    rwa [LTyR.at_wk] at h
  case app v _ ih =>
    intro γ y hs w hw
    exact ih γ _ y hs (by rw [← T.val_eq]; exact hw)
  case let_ v _ _ _ ih =>
    intro γ y hs w hw
    have h := ih (γ,I.val v.lg γ) y hs ⟨hw, (T.val_eq _ γ).symm⟩
    rwa [LTyR.at_wk] at h
  case letpair v _ _ _ ih =>
    intro γ y hs w hw
    have h := ih ((γ,(I.val v.lg γ).1),(I.val v.lg γ).2) y hs ⟨hw, T.val_eq _ γ⟩
    rwa [LTyR.at_wk, LTyR.at_wk] at h
  case case v _ _ _ _ _ _ hr hs =>
    intro γ y hj w hw
    simp only [Jumps] at hj
    cases he : I.val v.lg γ with
    | inl a =>
      rw [he] at hj
      have h := hr (γ,a) y hj ⟨hw, (T.val_eq _ γ).trans he⟩
      rwa [LTyR.at_wk] at h
    | inr a =>
      rw [he] at hj
      have h := hs (γ,a) y hj ⟨hw, (T.val_eq _ γ).trans he⟩
      rwa [LTyR.at_wk] at h
  case sletLab ht hu =>
    rintro γ x y ⟨z, hj, hk⟩ w hw
    exact ht γ z y hk (hu γ x z hj hw)
  case sletReg ht hu =>
    rintro γ y ⟨z, hj, hk⟩ w hw
    exact ht γ z y hk (hu γ z hj hw)
  case subLab sub h => exact fun γ x y hj w hw => h γ x y hj (sub.sound.1 γ x hw)
  case narrowLab sub h => exact fun γ x y hj w hw => sub.sound.1 γ y (h γ x y hj hw)
  case meet h g =>
    intro γ x y hj w hw
    rw [LTyR.at_meet] at hw
    exact hw.elim (fun hp => h γ x y hj hp) (fun hq => g γ x y hj hq)
  case frameLab h =>
    intro γ x y hj w hw
    rw [LTyR.at_star] at hw ⊢
    obtain ⟨p, q, hp, hq, j⟩ := hw
    exact ⟨p, q, h γ x y hj hp, hq, j⟩
  case exLab t _ h =>
    intro γ x y hj w hw
    rw [LTyR.at_ex] at hw
    obtain ⟨a, ha⟩ := hw
    have hh := h (γ,a) x y ((wkG t γ a x y).mpr hj) ha
    rwa [LTyR.at_wk] at hh
  case thenLab h =>
    intro γ x y hj
    rw [LTyR.at_seq, LTyR.at_seq]
    exact h γ x y hj
  case eqEffectLab _ he _ _ h _ _ =>
    intro γ x y hj
    rw [← LTyR.at_eq_of_set_eq he]
    exact h γ x y hj
  case bot => exact fun _ _ _ _ h => h.elim
  case conseq hp h => exact fun γ y hj w hw => h γ y hj (hp γ hw)
  case narrowReg sub h => exact fun γ y hj w hw => sub.sound.1 γ y (h γ y hj hw)
  case or h g => exact fun γ y hj w hw => hw.elim (fun hp => h γ y hj hp) (fun hq => g γ y hj hq)
  case frameReg h =>
    rintro γ y hj w ⟨p, q, hp, hq, j⟩
    rw [LTyR.at_star]
    exact ⟨p, q, h γ y hj hp, hq, j⟩
  case thenReg h =>
    intro γ y hj
    rw [LTyR.at_seq]
    exact h γ y hj
  case roInv h =>
    rintro γ y hj w ⟨p, q, hp, hq, j⟩
    rw [LTyR.at_seq, LTyR.at_star, LTyR.at_and]
    exact ⟨p, q, ⟨h γ y hj hp.1, hp.2⟩, hq, j⟩
  case exReg r _ _ h =>
    rintro γ y hj w ⟨a, ha⟩
    have hh := h (γ,a) y ((wkG r γ a () y).mpr hj) ha
    rwa [LTyR.at_wk] at hh
  all_goals first | exact fun _ _ h => False.elim h | exact fun _ _ _ h => False.elim h

end SSA.LoopRetraction.Proofs
