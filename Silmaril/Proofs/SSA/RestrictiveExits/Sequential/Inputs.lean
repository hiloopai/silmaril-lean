module

public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Action

/-! Extract compositional contracts for a sequential term. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open _root_.SSA.Conservativity.Sequential (embed)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

variable {Sg : Specs I} {B : S.Ty} {E : EffAlg I}

variable {L : LTyR I Γ l} {P : Assn I Γ} {A D : S.Ty}

def arg : LTyR I Γ (.arr A) → Assn I (A :: Γ)
  | .arr _ X _ => X

theorem app_in (t : Lbl S Γ l (.arr A)) (v : Tm S .pure Γ A)
    (h : Admits Sg B L (embed I (LTm.app t v)) P) :
    P.Entails ((arg (lab Sg B L t)).subst v) := by
  intro γ
  change P.sat γ ⊆ wp Sg B (embed I t) γ (L.at γ) (I.val v γ)
  exact h γ ()

theorem let_in {v : Tm S .pure Γ A} {r : Reg S (A :: Γ) l}
    (h : Admits Sg B L (embed I (LTm.let_ v r)) P) :
    Admits Sg B L.wk (embed I r) (P.wk.and (Assn.eqTop v)) := by
  rintro ⟨γ, x⟩ _ w ⟨hp, hx⟩
  change x = I.val v γ at hx
  rw [wk_at, hx]
  exact h γ () hp

theorem pair_in {v : Tm S .pure Γ (.prod A D)} {r : Reg S (D :: A :: Γ) l}
    (h : Admits Sg B L (embed I (LTm.letpair v r)) P) :
    Admits Sg B L.wk.wk (embed I r) (P.wk.wk.and (Assn.pairTop v)) := by
  rintro ⟨⟨γ, x⟩, y⟩ _ w ⟨hp, hx⟩
  change I.val v γ = (x, y) at hx
  rw [wk_at, wk_at]
  simpa only [embed, wp, hx] using h γ () hp

theorem case_in {v : Tm S .pure Γ (.sum A D)} {r : Reg S (A :: Γ) l} {s : Reg S (D :: Γ) l}
    (h : Admits Sg B L (embed I (LTm.case v r s)) P) :
    Admits Sg B L.wk (embed I r) (P.wk.and (Assn.inlTop v)) ∧
    Admits Sg B L.wk (embed I s) (P.wk.and (Assn.inrTop v)) := by
  constructor <;> rintro ⟨γ, x⟩ _ w ⟨hp, hx⟩
  · change I.val v γ = Sum.inl x at hx
    rw [wk_at]
    simpa only [embed, wp, hx, Sum.elim_inl] using h γ () hp
  · change I.val v γ = Sum.inr x at hx
    rw [wk_at]
    simpa only [embed, wp, hx, Sum.elim_inr] using h γ () hp

theorem op_in {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)} {r : Reg S (S.etrg f :: Γ) l}
    (h : Admits Sg B L (embed I (LTm.op f v r)) P) (γ : I.env Γ) :
    P.sat γ ⊆ action Sg B f (I.val v γ) (fun x => (reg Sg B L.wk r).sat (γ, x)) := by
  simp only [reg, wk_at L γ]
  exact h γ ()

theorem slet_in {s : Lbl S Γ l k} {u : LTm S Γ k p} {M : Entry I Γ p}
    (h : Admits Sg B L (embed I (LTm.slet s u)) M) : Admits Sg B (lab Sg B L s) (embed I u) M :=
  fun γ => by rw [lab_at]; exact h γ

theorem lab_sub {t : Lbl S Γ l k} {M : LTyR I Γ k}
    (h : Admits Sg B L (embed I t) M) : SubD (lab Sg B L t) (M.set .none) :=
  sub _ _ fun γ => by rw [lab_at]; exact h γ

theorem lam_in {r : Reg S (A :: Γ) l} {X : Assn I (A :: Γ)} {φ : Fx}
    (h : Admits Sg B L (embed I (LTm.lam r)) (.arr A X φ)) : Admits Sg B L.wk (embed I r) X := by
  rintro ⟨γ, x⟩ _
  rw [wk_at]
  exact h γ x

end Silmaril.SSA.RestrictiveExits.Sequential.Proofs
