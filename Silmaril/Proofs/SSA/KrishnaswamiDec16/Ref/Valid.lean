module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Valid.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Valid.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

section Rules

variable {m : Mode} {ε ε' : Fx} {l k k' : S.LTy} {L : LTyRD16 I Γ l}

theorem proof_validLab_none_iffD16 {M : LTyRD16 I Γ k} {t : RTmD16 I Γ l (.lab k)} :
    ValidLabD16 .part L t (M.set Fx.none) ↔ TypLabD16 L t M := by
  refine ⟨fun h γ e => ?_, fun h γ e => ?_⟩
  · have := (h γ e).triple
    rwa [LTyRD16.at_set] at this
  · rw [LTyRD16.fx_set_apply, LTyRD16.at_set]
    exact Machine.holdsL_none_iff.2 (h γ e)

theorem ValidLabD16.proof_fst {M₁ : LTyRD16 I Γ k} {M₂ : LTyRD16 I Γ k'} {t : RTmD16 I Γ l (.lab (.prod k k'))}
    (h : ValidLabD16 m L t (.prod M₁ M₂)) : ValidLabD16 m L (.fst t) M₁ := fun γ e => by
  have := h γ (.inl e)
  have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
  rw [e1] at this
  exact this

theorem ValidLabD16.proof_snd {M₁ : LTyRD16 I Γ k} {M₂ : LTyRD16 I Γ k'} {t : RTmD16 I Γ l (.lab (.prod k k'))}
    (h : ValidLabD16 m L t (.prod M₁ M₂)) : ValidLabD16 m L (.snd t) M₂ := fun γ e => by
  have := h γ (.inr e)
  have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
  rw [e1] at this
  exact this

theorem ValidLabD16.proof_pair {M₁ : LTyRD16 I Γ k} {M₂ : LTyRD16 I Γ k'} {t : RTmD16 I Γ l (.lab k)}
    {s : RTmD16 I Γ l (.lab k')} (ht : ValidLabD16 m L t M₁) (hs : ValidLabD16 m L s M₂) :
    ValidLabD16 m L (.pair t s) (.prod M₁ M₂) := fun γ e => by
  cases e with
  | inl e =>
    have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
    rw [e1]
    exact ht γ e
  | inr e =>
    have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
    rw [e1]
    exact hs γ e

theorem ValidLabD16.proof_lam {A : S.Ty} {P : AssnD16 I (A :: Γ)} {r : RTmD16 I (A :: Γ) l .reg}
    (h : ValidRegD16 m L.wk r P ε) : ValidLabD16 m L (.lam r) (.arr A P ε) := fun γ a => by
  have := h (γ, a)
  rw [LTyRD16.post_wk, LTyRD16.fx_wk, supp_consD16] at this
  exact this

theorem ValidRegD16.proof_app {A : S.Ty} {P : AssnD16 I (A :: Γ)} {t : RTmD16 I Γ l (.lab (.arr A))}
    (h : ValidLabD16 m L t (.arr A P ε)) (v : Tm S .pure Γ A) :
    ValidRegD16 m L (.app t v) (P.subst v) ε := fun γ => by
  have := h γ (I.val v γ)
  rw [Finset.union_eq_left.2 (supp_valD16 v γ)] at this
  exact this

theorem ValidRegD16.proof_let_ {A : S.Ty} {P : AssnD16 I Γ} {v : Tm S .pure Γ A} {r : RTmD16 I (A :: Γ) l .reg}
    (h : ValidRegD16 m L.wk r (P.wk.and (AssnD16.eqTop v)) ε) : ValidRegD16 m L (.let_ v r) P ε :=
  fun γ => by
    have := h (γ, I.val v γ)
    rw [LTyRD16.post_wk, LTyRD16.fx_wk, supp_cons_valD16] at this
    exact this.mono fun w hw => ⟨hw, rfl⟩

theorem ValidRegD16.proof_letpair {A B : S.Ty} {P : AssnD16 I Γ} {v : Tm S .pure Γ (.prod A B)}
    {r : RTmD16 I (B :: A :: Γ) l .reg}
    (h : ValidRegD16 m L.wk.wk r (P.wk.wk.and (AssnD16.pairTop v)) ε) :
    ValidRegD16 m L (.letpair v r) P ε := fun γ => by
  have := h ((γ, (I.val v γ).1), (I.val v γ).2)
  rw [LTyRD16.post_wk, LTyRD16.post_wk, LTyRD16.fx_wk, LTyRD16.fx_wk] at this
  have e1 : supp (𝔸 := 𝔸) (((γ, (I.val v γ).1), (I.val v γ).2) : I.env (B :: A :: Γ)) =
      supp γ := by
    have h0 : supp (𝔸 := 𝔸) (((γ, (I.val v γ).1), (I.val v γ).2) : I.env (B :: A :: Γ)) =
        supp γ ∪ supp (I.val v γ).1 ∪ supp (I.val v γ).2 := by
      have := supp_consD16 (Γ := A :: Γ) (A := B) ((γ, (I.val v γ).1) : I.env (A :: Γ))
        (I.val v γ).2
      rw [supp_consD16] at this
      exact this
    rw [h0, Finset.union_assoc]
    have h1 : supp (𝔸 := 𝔸) (I.val v γ).1 ∪ supp (I.val v γ).2 = supp (I.val v γ) :=
      (supp_prod _ _).symm
    rw [h1]
    exact Finset.union_eq_left.2 (supp_valD16 v γ)
  rw [e1] at this
  exact this.mono fun w hw => ⟨hw, rfl⟩

theorem ValidRegD16.proof_case {A B : S.Ty} {P : AssnD16 I Γ} {v : Tm S .pure Γ (.sum A B)}
    {r₁ : RTmD16 I (A :: Γ) l .reg} {r₂ : RTmD16 I (B :: Γ) l .reg}
    (h₁ : ValidRegD16 m L.wk r₁ (P.wk.and (AssnD16.inlTop v)) ε)
    (h₂ : ValidRegD16 m L.wk r₂ (P.wk.and (AssnD16.inrTop v)) ε') :
    ValidRegD16 m L (.case v r₁ r₂) P (ε.both ε') := fun γ => by
  have hs := supp_valD16 v γ
  simp only [RTmD16.den]
  cases hv : I.val v γ with
  | inl a =>
    have := h₁ (γ, a)
    rw [LTyRD16.post_wk, LTyRD16.fx_wk, supp_consD16] at this
    have e1 : supp (𝔸 := 𝔸) a ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inl a : I.ty (.sum A B)) = supp a := supp_inl a
      rwa [e2] at hs
    rw [Finset.union_eq_left.2 e1] at this
    exact (this.mono fun w hw => ⟨hw, hv⟩).sub (Fx.both_le_left _ _)
  | inr b =>
    have := h₂ (γ, b)
    rw [LTyRD16.post_wk, LTyRD16.fx_wk, supp_consD16] at this
    have e1 : supp (𝔸 := 𝔸) b ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inr b : I.ty (.sum A B)) = supp b := supp_inr b
      rwa [e2] at hs
    rw [Finset.union_eq_left.2 e1] at this
    exact (this.mono fun w hw => ⟨hw, hv⟩).sub (Fx.both_le_right _ _)

theorem proof_holdsL_emptyD16 {X : Type} [Nominal 𝔸 X] (c : I.T X) (Q : Set (X × W)) (D₀ : Finset 𝔸)
    (e : X → Fx) : I.M.HoldsL m ε D₀ c ∅ Q e := by
  have := Machine.HoldsL.union (M := I.M) (m := m) (ε := ε) (D₀ := D₀) (c := c) (Q := Q) (e := e)
    (P := fun i : Empty => i.elim) fun i => i.elim
  exact this.mono fun w hw => hw.elim

theorem ValidLabD16.proof_sub {M M' : LTyRD16 I Γ k} {t : RTmD16 I Γ l (.lab k)} (h : ValidLabD16 m L t M)
    (hM : M.Sub M') : ValidLabD16 m L t M' := fun γ e => by
  by_cases hne : (M'.at γ e).Nonempty
  · exact ((h γ e).mono (hM.1 γ e)).sub (hM.2 γ e hne)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact proof_holdsL_emptyD16 _ _ _ _

theorem ValidLabD16.proof_meet {M M' : LTyRD16 I Γ k} {t : RTmD16 I Γ l (.lab k)} (h : ValidLabD16 m L t M)
    (h' : ValidLabD16 m L t M') : ValidLabD16 m L t (M.meet M') := fun γ e => by
  rw [LTyRD16.at_meet, LTyRD16.fx_meet]
  have hb : ∀ b : Bool, I.M.HoldsL m ((M.fx e).both (M'.fx e)) (supp γ ∪ supp e) (t.den γ e)
      (cond b (M.at γ e) (M'.at γ e)) (L.post γ) L.fx := fun b => by
    cases b
    · exact (h' γ e).sub (Fx.both_le_right _ _)
    · exact (h γ e).sub (Fx.both_le_left _ _)
  exact (Machine.HoldsL.union hb).mono fun w hw =>
    hw.elim (fun h1 => ⟨true, h1⟩) fun h1 => ⟨false, h1⟩

theorem ValidRegD16.proof_or {P P' : AssnD16 I Γ} {r : RTmD16 I Γ l .reg} (h : ValidRegD16 m L r P ε)
    (h' : ValidRegD16 m L r P' ε) : ValidRegD16 m L r (P.or P') ε := fun γ => by
  have hb : ∀ b : Bool, I.M.HoldsL m ε (supp γ) (r.den γ) (cond b (P.sat γ) (P'.sat γ))
      (L.post γ) L.fx := fun b => by
    cases b
    · exact h' γ
    · exact h γ
  exact (Machine.HoldsL.union hb).mono fun w hw =>
    hw.elim (fun h1 => ⟨true, h1⟩) fun h1 => ⟨false, h1⟩

theorem ValidRegD16.proof_seq {P : AssnD16 I Γ} {r : RTmD16 I Γ l .reg} (h : ValidRegD16 m L r P ε) (δ : Fx) :
    ValidRegD16 m (L.seq δ) r P (ε.both δ) := fun γ => by
  rw [LTyRD16.post_seq, LTyRD16.fx_seq]
  exact (h γ).seq δ

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

omit hI hW1 in
theorem ValidRegD16.proof_narrow {L' : LTyRD16 I Γ l} {P : AssnD16 I Γ} {r : RTmD16 I Γ l .reg}
    (h : ValidRegD16 m L r P ε) (hL : L'.Sub L) : ValidRegD16 m L' r P ε := fun γ =>
  (h γ).conseq_on (Machine.withGhost_equivariant hE)
    (L.supports_post γ) (L'.supports_post γ) L.fx_inv L'.fx_inv (le_refl _)
    (fun q hq => hL.1 γ q.1 hq) fun q hq => hL.2 γ q.1 ⟨q.2, hq⟩

omit hI hW1 in
theorem ValidLabD16.proof_narrow {L' : LTyRD16 I Γ l} {M : LTyRD16 I Γ k} {t : RTmD16 I Γ l (.lab k)}
    (h : ValidLabD16 m L t M) (hL : L'.Sub L) : ValidLabD16 m L' t M := fun γ e =>
  (h γ e).conseq_on (Machine.withGhost_equivariant hE)
    (L.supports_post γ) (L'.supports_post γ) L.fx_inv L'.fx_inv (le_refl _)
    (fun q hq => hL.1 γ q.1 hq) fun q hq => hL.2 γ q.1 ⟨q.2, hq⟩

theorem ValidRegD16.proof_slet {M : LTyRD16 I Γ k} {P : AssnD16 I Γ} {t : RTmD16 I Γ l (.lab k)}
    {r : RTmD16 I Γ k .reg} (ht : ValidLabD16 m L t M) (hr : ValidRegD16 m M r P ε) :
    ValidRegD16 m L (.slet t r) P ε := fun γ =>
  Machine.HoldsL.bind (Machine.withGhost_equivariant hE) (Machine.withGhost_noInvent hI hW1) hW1
    (r.supports_den γ) (t.funSupports_den γ) (M.supports_post γ) (L.supports_post γ)
    M.fx_inv L.fx_inv (hr γ) fun x => ht γ x

theorem ValidLabD16.proof_slet {M : LTyRD16 I Γ k} {K : LTyRD16 I Γ k'} {t : RTmD16 I Γ l (.lab k)}
    {s : RTmD16 I Γ k (.lab k')} (ht : ValidLabD16 m L t M) (hs : ValidLabD16 m M s K) :
    ValidLabD16 m L (.slet t s) K := fun γ e =>
  Machine.HoldsL.bind (Machine.withGhost_equivariant hE) (Machine.withGhost_noInvent hI hW1) hW1
    ((s.funSupports_den γ).apply e) (t.funSupports_den γ) (M.supports_post γ)
    (L.supports_post γ) M.fx_inv L.fx_inv (hs γ e)
    fun x => (ht γ x).monoD (by intro a; simp only [Finset.mem_union]; tauto)

theorem ValidLabD16.proof_fix {K : LTyRD16 I Γ k} {M : LTyRD16 I Γ k'} {s : RTmD16 I Γ l (.lab k)}
    {t : RTmD16 I Γ (.prod k k') (.lab k')} (hs : ValidLabD16 .part L s K)
    (ht : ValidLabD16 .part (.prod K M) t M) :
    ValidLabD16 .part L (.fix s t) M := fun γ e => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  have hd := Machine.HoldsL.dagger hM hN hW1 (D₀ := supp γ) (c := t.den γ) (Q := K.post γ)
    (I := M.post γ) (e := K.fx) (eI := M.fx) (t.funSupports_den γ) (K.supports_post γ)
    (by rw [← LTyRD16.post_prod]; exact (LTyRD16.prod K M).supports_post γ) K.fx_inv M.fx_inv
    (fun x => by have := ht γ x; rwa [LTyRD16.post_prod, LTyRD16.fx_prod] at this) e
  show I.M.HoldsL .part (M.fx e) (supp γ ∪ supp e)
    (Tree.bind (Tree.dagger (t.den γ) e) (s.den γ)) (M.at γ e) (L.post γ) L.fx
  exact Machine.HoldsL.bind hM hN hW1 ((FunSupports.dagger (t.funSupports_den γ)).apply e)
    (s.funSupports_den γ) (K.supports_post γ) (L.supports_post γ) K.fx_inv L.fx_inv hd
    fun x => (hs γ x).monoD (by intro a; simp only [Finset.mem_union]; tauto)

omit hI in
theorem ValidLabD16.proof_eqEffect {M₀ M : LTyRD16 I Γ k} {t t' : RTmD16 I Γ l (.lab k)}
    (h : ValidLabD16 m L t M₀) (hM : M₀.set Fx.none = M.set Fx.none) (hA : AgreeLabD16 t t' M)
    (h' : ValidLabD16 .part L t' M) : ValidLabD16 m L t M := fun γ e => by
  have h0 := h γ e
  rw [LTyRD16.at_eq_of_set_eq hM] at h0
  exact h0.of_agree (Machine.withGhost_equivariant hE) hW1 (hA γ e) (h' γ e)

omit hI in
theorem ValidRegD16.proof_roInv {P : AssnD16 I Γ} {r : RTmD16 I Γ l .reg} (h : ValidRegD16 m L r P ε)
    (hro : ε.ro) (F' F : AssnD16 I Γ) (δ : Fx) :
    ValidRegD16 m (((L.and F').star F).seq δ) r ((P.and F').star F) (ε.both δ) := by
  refine ValidRegD16.proof_seq (fun γ => ?_) δ
  have h1 := (h γ).roInv (Machine.withGhost_equivariant hE)
    (L.supports_post γ) (F'.supports γ) L.fx_inv hro
  have e1 : {q : I.lab l × W | q ∈ L.post γ ∧ q.2 ∈ F'.sat γ} = (L.and F').post γ := by
    ext q
    show _ ↔ q.2 ∈ (L.and F').at γ q.1
    rw [LTyRD16.at_and]
    rfl
  rw [e1, ← LTyRD16.fx_and L F'] at h1
  rw [LTyRD16.post_star, LTyRD16.fx_star]
  exact h1.frame hW1 ((L.and F').supports_post γ) (F.supports γ) (L.and F').fx_inv

end Rules

end Ref

end SSA
