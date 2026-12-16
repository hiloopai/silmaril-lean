module

public import Silmaril.Proofs.SSA.RestrictiveExits.Action

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}
  {Sg : Specs I} {B : S.Ty} {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool}

variable {L : LTyR T.parts Γ l} {P : CAssn T Γ} {A D : S.Ty}

def arg : LTyR T.parts Γ (.arr A) → CAssn T (A :: Γ)
  | .arr _ X _ => X

theorem app_in (t : Lbl S Γ l (.arr A)) (v : Tm S .pure Γ A)
    (h : Admits Sg B L ((LTm.app t v).emb T) P) :
    P.Entails ((arg (lab Sg B L t)).subst v) := by
  intro γ
  change P.sat γ ⊆ wp Sg B (t.emb T) γ (L.at γ) (T.parts.val v γ)
  rw [T.val_eq]
  exact h γ ()

theorem let_in {v : Tm S .pure Γ A} {r : Reg S (A :: Γ) l}
    (h : Admits Sg B L ((LTm.let_ v r).emb T) P) :
    Admits Sg B L.wk (r.emb T) (P.wk.and (Assn.eqTop v)) := by
  rintro ⟨γ, x⟩ _ w ⟨hp, hx⟩
  change x = T.parts.val v γ at hx
  rw [wk_at, hx, T.val_eq]
  exact h γ () hp

theorem pair_in {v : Tm S .pure Γ (.prod A D)} {r : Reg S (D :: A :: Γ) l}
    (h : Admits Sg B L ((LTm.letpair v r).emb T) P) :
    Admits Sg B L.wk.wk (r.emb T) (P.wk.wk.and (Assn.pairTop v)) := by
  rintro ⟨⟨γ, x⟩, y⟩ _ w ⟨hp, hx⟩
  change T.parts.val v γ = (x, y) at hx
  rw [T.val_eq] at hx
  rw [wk_at, wk_at]
  simpa only [LTm.emb, wp, hx] using h γ () hp

theorem case_in {v : Tm S .pure Γ (.sum A D)} {r : Reg S (A :: Γ) l} {s : Reg S (D :: Γ) l}
    (h : Admits Sg B L ((LTm.case v r s).emb T) P) :
    Admits Sg B L.wk (r.emb T) (P.wk.and (Assn.inlTop v)) ∧
    Admits Sg B L.wk (s.emb T) (P.wk.and (Assn.inrTop v)) := by
  constructor <;> rintro ⟨γ, x⟩ _ w ⟨hp, hx⟩
  · change T.parts.val v γ = Sum.inl x at hx
    rw [T.val_eq] at hx
    rw [wk_at]
    simpa only [LTm.emb, wp, hx, Sum.elim_inl] using h γ () hp
  · change T.parts.val v γ = Sum.inr x at hx
    rw [T.val_eq] at hx
    rw [wk_at]
    simpa only [LTm.emb, wp, hx, Sum.elim_inr] using h γ () hp

theorem op_in {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)} {r : Reg S (S.etrg f :: Γ) l}
    (h : Admits Sg B L ((LTm.op f v r).emb T) P) (γ : I.env Γ) :
    P.sat γ ⊆ action Sg B f (I.val v γ) (fun x => (reg Sg B L.wk r).sat (γ, x)) := by
  simp only [reg, wk_at L γ]
  exact h γ ()

theorem slet_in {s : Lbl S Γ l k} {u : LTm S Γ k p} {M : Refinement T Γ p}
    (h : Admits Sg B L ((LTm.slet s u).emb T) M) : Admits Sg B (lab Sg B L s) (u.emb T) M :=
  fun γ => by rw [lab_at]; exact h γ

theorem lab_sub {t : Lbl S Γ l k} {M : LTyR T.parts Γ k}
    (h : Admits Sg B L (t.emb T) M) : SubD (lab Sg B L t) (M.set .none) :=
  sub _ _ fun γ => by rw [lab_at]; exact h γ

theorem lam_in {r : Reg S (A :: Γ) l} {X : CAssn T (A :: Γ)} {φ : Fx}
    (h : Admits Sg B L ((LTm.lam r).emb T) (.arr A X φ)) : Admits Sg B L.wk (r.emb T) X := by
  rintro ⟨γ, x⟩ _
  rw [wk_at]
  exact h γ x

-- Use the closed bound construction of Conservativity.Typing (private there).
-- Effects assembled from closed generators can be pulled out of every value binder.
private inductive Bound (S : Sig) where
  | inhale
  | one
  | op (f : S.EOp) (tail : Bound S)
  | join (a b : Bound S)

private def Bound.eval (𝓔 : CEffAlg T) (Γ : Ctx S) : Bound S → 𝓔.E Γ
  | .inhale => 𝓔.inhale
  | .one => 𝓔.one
  | .op f a => 𝓔.seq (𝓔.actAny f) (a.eval 𝓔 Γ)
  | .join a b => 𝓔.join (a.eval 𝓔 Γ) (b.eval 𝓔 Γ)

private theorem Bound.wk (a : Bound S) (A : S.Ty) :
    𝓔.wk (A := A) (a.eval 𝓔 Γ) = a.eval 𝓔 (A :: Γ) := by
  rw [𝓔.wk_eq]
  induction a with
  | inhale => exact 𝓔.subst_inhale _
  | one => exact 𝓔.subst_one _
  | op f a ih => simp only [eval, 𝓔.subst_seq, 𝓔.subst_actAny, ih]
  | join a b ih ik => simp only [eval, 𝓔.subst_join, ih, ik]


private def Bounded (Sg : Specs I) (B : S.Ty) (𝓔 : CEffAlg T) (L : LTyR T.parts Γ l) :
    {p : S.CTy} → LTm S Γ l p → Prop
  | .reg, r => ∀ P, Admits Sg B L (r.emb T) P →
      ∃ a : Bound S, CDer Sg 𝓔 (empty T) (.reg .part L (r.emb T) P (a.eval 𝓔 Γ))
  | .lab _, t => CDer Sg 𝓔 (empty T) (.lab .part L (t.emb T) (lab Sg B L t))

private theorem bounded (u : LTm S Γ l p) (L : LTyR T.parts Γ l) : Bounded Sg B 𝓔 L u := by
  induction u with
  | stoup =>
    apply CDer.subLab .part (.stoup _)
    rw [← lab_set]
    exact sub _ _ (lab_self Sg B L .stoup)
  | top => exact .top _
  | fst t ih => exact .fst _ (ih L)
  | snd t ih => exact .snd _ (ih L)
  | pair s t ih ik => exact .pair _ (ih L) (ik L)
  | fix s t ih ik =>
    have ht := CDer.subLab .part (ik _) (lab_sub (lab_fix Sg B L s t))
    rw [lab_set] at ht
    exact .fix (ih L) ht
  | lam r ih =>
    obtain ⟨a, hr⟩ := ih L.wk _ (lam_in (lab_self Sg B L (.lam r)))
    exact .subLab _ (.lam _ hr) (.arr (fun _ _ hx => hx) (Fx.le_none _))
  | app t v ih =>
    intro P h
    exact ⟨.inhale, .conseq _ (.app _ (ih L) v
      ⟨𝓔.not_inhale .ro, 𝓔.not_inhale .det, 𝓔.not_inhale .nb⟩) (app_in t v h)⟩
  | abort v => exact fun _ _ => ⟨.one, .abort _ v⟩
  | let_ v r ih =>
    intro P h
    obtain ⟨a, hr⟩ := ih _ _ (let_in h)
    exact ⟨a, .let_ _ (by rw [Bound.wk]; exact hr)⟩
  | letpair v r ih =>
    intro P h
    obtain ⟨a, hr⟩ := ih _ _ (pair_in h)
    exact ⟨a, .letpair _ (by rw [Bound.wk, Bound.wk]; exact hr)⟩
  | case v r s ih ik =>
    intro P h
    obtain ⟨a, hr⟩ := ih _ _ (case_in h).1
    obtain ⟨d, hs⟩ := ik _ _ (case_in h).2
    refine ⟨.join a d, .case _ ?_ ?_⟩ <;> rw [Bound.wk] <;> assumption
  | op f v r ih =>
    intro P h
    obtain ⟨a, hr⟩ := ih _ _ (reg_self Sg B L.wk r)
    exact ⟨.op f a, type_op (by rw [Bound.wk]; exact hr) (op_in h)⟩
  | @slet Γ l k p s u ih ik =>
    cases p with
    | lab m =>
      have ht := CDer.subLab .part (ik _) (lab_sub (slet_in (lab_self Sg B L (.slet s u))))
      rw [lab_set] at ht
      exact .sletLab _ (ih L) ht
    | reg =>
      intro P h
      obtain ⟨a, hr⟩ := ik _ _ (slet_in h)
      exact ⟨a, .sletReg _ (ih L) hr⟩

theorem typed_reg {r : Reg S Γ l} (h : Admits Sg B L (r.emb T) P) :
    Typed Sg 𝓔 (empty T) L r P := by
  obtain ⟨a, hr⟩ := bounded (𝓔 := 𝓔) r L P h
  exact ⟨_, hr⟩

theorem typed_lab {t : Lbl S Γ l k} {M : LTyR T.parts Γ k} (h : Admits Sg B L (t.emb T) M) :
    Typed Sg 𝓔 (empty T) L t (M.set .none) :=
  .subLab .part (bounded t L) (lab_sub h)

end Silmaril.SSA.RestrictiveExits.Proofs
