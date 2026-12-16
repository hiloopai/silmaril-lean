module

public import Silmaril.Proofs.SSA.RestrictiveExits.Action
public import Silmaril.SSA.Krishnaswami.Run.Sim.Thms

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}
  {Sg : Specs I} {B : S.Ty} {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool}

private theorem law {Ty : CJudg T 𝓔 → Prop} {L : LTyR T.parts Γ l}
    {r s : CTm T Γ l .reg} {P : CAssn T Γ} (h : CLaw 𝓔 (empty T) Ty b L r s P) :
    CLaw 𝓔 Ax Ty b L r s P := by
  cases h
  case ax bad => exact bad.elim
  all_goals rule_by_tag SSA.Ref.CLaw <;> assumption

theorem extend {j : CJudg T 𝓔} (h : CDer Sg 𝓔 (empty T) j) : CDer Sg 𝓔 Ax j := by
  induction h
  case law h _ _ _ it il ir => exact .law (law h) it il ir
  all_goals rule_by_tag SSA.Ref.CDer <;> assumption

def Framed {X} (d : Owned T) (Q R : Family T X) : Prop :=
  ∀ x w h, w ∈ Q x → Join w d h → h ∈ R x

theorem framed (t : CTm T Γ l p) (γ : I.env Γ) {d} {Q R : Family T (I.lab l)}
    (ok : Framed d Q R) : Framed d (wp Sg B t γ Q) (wp Sg B t γ R) := by
  induction t <;> intro x w h hw j
  case stoup => exact ok _ _ _ hw j
  case fst t ih => exact ih γ ok (.inl x) _ _ hw j
  case snd t ih => exact ih γ ok (.inr x) _ _ hw j
  case pair t u it iu =>
    cases x with
    | inl x => exact it γ ok x _ _ hw j
    | inr x => exact iu γ ok x _ _ hw j
  case lam r ih => exact ih (γ, x) ok () _ _ hw j
  case app t v ih => exact ih γ ok (I.val v γ) _ _ hw j
  case let_ v r ih => exact ih _ ok x _ _ hw j
  case letpair v r ih => exact ih _ ok x _ _ hw j
  case case v r s ir is =>
    simp only [wp] at hw ⊢
    cases hv : I.val v γ <;> rw [hv] at hw
    · exact ir _ ok x _ _ hw j
    · exact is _ ok x _ _ hw j
  case abort v => exact (I.val v γ).elim
  case top => exact x.elim
  case slet t u it iu => exact iu γ (it γ ok) x _ _ hw j
  case fix s t is it =>
    obtain ⟨M, hM, hw⟩ := hw
    let N := fun y => {v | ∃ a ∈ M y, Join a d v}
    have sends : Framed d M N := fun _ _ _ h j => ⟨_, h, j⟩
    refine ⟨N, ?_, sends _ _ _ hw j⟩
    have body := it γ (Q := Sum.elim (wp Sg B s γ Q) M)
      (R := Sum.elim (wp Sg B s γ R) N) (by
        rintro (y|y)
        · exact is γ ok y
        · exact sends y)
    rintro y v ⟨a, ha, hj⟩
    exact body _ _ _ (hM _ ha) hj
  case op f v r ih =>
    obtain ⟨g, z, a, c, ha, hc, hj⟩ := hw
    obtain ⟨cd, hcd, hj'⟩ := join_assoc hj j
    refine ⟨g, z, a, cd, ha, ?_, hj'⟩
    intro y hy b hb u hu
    obtain ⟨bc, hbc, hj''⟩ := join_assoc' hu hcd
    exact ih (γ, y) ok () _ _ (hc y hy b hb bc hbc) hj''
  all_goals trivial

def Covers (I : Ref.Model 𝔸 S W) (A B : S.Ty) : Prop :=
  ∀ a : I.ty A, ∃ b : I.ty B, supp (𝔸 := 𝔸) a ⊆ supp b

def Large (I : Ref.Model 𝔸 S W) (P : S.Ty → Prop) : Prop :=
  ∃ A, ∀ B, Covers I A B → P B

theorem Large.get {P : S.Ty → Prop} (h : Large I P) : ∃ B, P B :=
  ⟨h.choose, h.choose_spec _ fun a => ⟨a, Finset.Subset.rfl⟩⟩

theorem Large.all {P : S.Ty → Prop} (h : ∀ B, P B) : Large I P := ⟨.unit, fun B _ => h B⟩

theorem Large.map {P Q : S.Ty → Prop} (h : Large I P) (f : ∀ B, P B → Q B) : Large I Q :=
  ⟨h.choose, fun B k => f B (h.choose_spec B k)⟩

theorem Large.two {P Q R : S.Ty → Prop} (h : Large I P) (k : Large I Q)
    (f : ∀ B, P B → Q B → R B) : Large I R := by
  obtain ⟨A, ha⟩ := h
  obtain ⟨D, hd⟩ := k
  refine ⟨.sum A D, fun B c => f B (ha _ ?_) (hd _ ?_)⟩
  · intro a
    simpa only [Res.supp_inl] using c (.inl a)
  · intro a
    simpa only [Res.supp_inr] using c (.inr a)

theorem cover_env (Γ : Ctx S) : Large I fun B => ∀ γ : I.env Γ,
    ∃ z : I.ty B, supp (𝔸 := 𝔸) γ ⊆ supp z := by
  have h : ∃ A : S.Ty, ∀ γ : I.env Γ, ∃ a : I.ty A, supp (𝔸 := 𝔸) γ ⊆ supp a := by
    induction Γ with
    | nil => exact ⟨.unit, fun γ => ⟨γ, Finset.Subset.rfl⟩⟩
    | cons X Γ ih =>
      obtain ⟨A, h⟩ := ih
      refine ⟨.prod A X, ?_⟩
      rintro ⟨γ, x⟩
      obtain ⟨a, ha⟩ := h γ
      refine ⟨(a, x), ?_⟩
      rw [supp_prod, supp_prod]
      exact Finset.union_subset_union ha Finset.Subset.rfl
  obtain ⟨A, h⟩ := h
  refine ⟨A, fun B c γ => ?_⟩
  obtain ⟨a, ha⟩ := h γ
  obtain ⟨z, hz⟩ := c a
  exact ⟨z, ha.trans hz⟩

end Silmaril.SSA.RestrictiveExits.Proofs
