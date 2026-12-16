module

public import Silmaril.Proofs.SSA.RestrictiveExits.Terminating.Naturality
public import Silmaril.Proofs.SSA.RestrictiveExits.Typing

/-! # Represent the inductive domains by pinned label assertions -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Terminating.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m n : S.LTy} {p : S.CTy}

open RestrictiveExits.Proofs (represent represent_at sub prod_at wk_at arg sum_le)

section Labels

variable (Sg : Specs I) (B : S.Ty) (L : LTyR T.parts Γ l)

def lab (t : Lbl S Γ l k) : LTyR T.parts Γ k :=
  represent k (fun γ => twp Sg B (t.emb T) γ (L.at γ))
    (fun π γ => perm π _ γ (LTyR.at_smul_mem π L γ))

theorem lab_at (t : Lbl S Γ l k) (γ) : (lab Sg B L t).at γ = twp Sg B (t.emb T) γ (L.at γ) :=
  represent_at _ _ _

theorem lab_fix {m : S.LTy} (s : Lbl S Γ l k) (t : Lbl S Γ (.prod k m) m) :
    Admitted Sg B (.prod (lab Sg B L s) (lab Sg B L (.fix s t))) t (lab Sg B L (.fix s t)) := by
  intro γ
  simp only [entries, prod_at, lab_at, LTm.emb, twp]
  exact (unroll (fun _ _ h => mono (t.emb T) γ (sum_le le_rfl h))).le

theorem lab_self (s : Lbl S Γ l k) : Admitted Sg B L s (lab Sg B L s) :=
  fun γ => (lab_at Sg B L s γ).le


end Labels

-- As for partial inputs, only assertion inclusions are needed.
variable {Sg : Specs I} {B : S.Ty}
variable {L : LTyR T.parts Γ l} {P : CAssn T Γ} {A D : S.Ty}

theorem app_in (t : Lbl S Γ l (.arr A)) (v : Tm S .pure Γ A)
    (h : Admitted Sg B L (LTm.app t v) P) :
    P.Entails ((arg (lab Sg B L t)).subst v) := by
  intro γ
  change P.sat γ ⊆ twp Sg B (t.emb T) γ (L.at γ) (T.parts.val v γ)
  rw [T.val_eq]
  exact h γ ()

theorem let_in {v : Tm S .pure Γ A} {r : Reg S (A :: Γ) l}
    (h : Admitted Sg B L (LTm.let_ v r) P) :
    Admitted Sg B L.wk r (P.wk.and (Assn.eqTop v)) := by
  rintro ⟨γ, x⟩ _ w ⟨hp, hx⟩
  change x = T.parts.val v γ at hx
  rw [wk_at, hx, T.val_eq]
  exact h γ () hp

theorem pair_in {v : Tm S .pure Γ (.prod A D)} {r : Reg S (D :: A :: Γ) l}
    (h : Admitted Sg B L (LTm.letpair v r) P) :
    Admitted Sg B L.wk.wk r (P.wk.wk.and (Assn.pairTop v)) := by
  rintro ⟨⟨γ, x⟩, y⟩ _ w ⟨hp, hx⟩
  change T.parts.val v γ = (x, y) at hx
  rw [T.val_eq] at hx
  rw [wk_at, wk_at]
  simpa only [LTm.emb, twp, hx] using h γ () hp

theorem case_in {v : Tm S .pure Γ (.sum A D)} {r : Reg S (A :: Γ) l} {s : Reg S (D :: Γ) l}
    (h : Admitted Sg B L (LTm.case v r s) P) :
    Admitted Sg B L.wk r (P.wk.and (Assn.inlTop v)) ∧
    Admitted Sg B L.wk s (P.wk.and (Assn.inrTop v)) := by
  constructor <;> rintro ⟨γ, x⟩ _ w ⟨hp, hx⟩
  · change T.parts.val v γ = Sum.inl x at hx
    rw [T.val_eq] at hx
    rw [wk_at]
    simpa only [LTm.emb, twp, hx, Sum.elim_inl] using h γ () hp
  · change T.parts.val v γ = Sum.inr x at hx
    rw [T.val_eq] at hx
    rw [wk_at]
    simpa only [LTm.emb, twp, hx, Sum.elim_inr] using h γ () hp

theorem slet_in {s : Lbl S Γ l k} {u : LTm S Γ k p} {M : Refinement T Γ p}
    (h : Admitted Sg B L (LTm.slet s u) M) : Admitted Sg B (lab Sg B L s) u M :=
  fun γ => by rw [lab_at]; exact h γ

theorem lab_sub {t : Lbl S Γ l k} {M : LTyR T.parts Γ k}
    (h : Admitted Sg B L t M) : SubD (lab Sg B L t) (M.set .none) :=
  sub _ _ fun γ => by rw [lab_at]; exact h γ

theorem lam_in {r : Reg S (A :: Γ) l} {X : CAssn T (A :: Γ)} {φ : Fx}
    (h : Admitted Sg B L (LTm.lam r) (.arr A X φ)) : Admitted Sg B L.wk r X := by
  rintro ⟨γ, x⟩ _
  rw [wk_at]
  exact h γ x

end Silmaril.SSA.RestrictiveExits.Terminating.Arguments
