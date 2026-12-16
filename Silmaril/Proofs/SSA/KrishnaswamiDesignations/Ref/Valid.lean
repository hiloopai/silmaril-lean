module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Valid.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Valid.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S}

variable {I : Model 𝔸 𝒟 W}

section Rules

variable {m : Mode} {ε ε' : Fx} {l k k' : S.LTy} {L : LTyR I♭ Γ l}

theorem proof_validLab_none_iff {M : LTyR I♭ Γ k} {t : RTm I♭ Γ l (.lab k)} :
    ValidLab .part L t (M.set Fx.none) ↔ TypLab L t M := by
  refine ⟨fun h γ e => ?_, fun h γ e => ?_⟩
  · have := (h γ e).triple
    rwa [LTyR.at_set] at this
  · rw [LTyR.fx_set_apply, LTyR.at_set]
    exact Machine.holdsL_none_iff.2 (h γ e)

theorem ValidLab.proof_fst {M₁ : LTyR I♭ Γ k} {M₂ : LTyR I♭ Γ k'} {t : RTm I♭ Γ l (.lab (.prod k k'))}
    (h : ValidLab m L t (.prod M₁ M₂)) : ValidLab m L (.fst t) M₁ := fun γ e => by
  have := h γ (.inl e)
  have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
  rw [e1] at this
  exact this

theorem ValidLab.proof_snd {M₁ : LTyR I♭ Γ k} {M₂ : LTyR I♭ Γ k'} {t : RTm I♭ Γ l (.lab (.prod k k'))}
    (h : ValidLab m L t (.prod M₁ M₂)) : ValidLab m L (.snd t) M₂ := fun γ e => by
  have := h γ (.inr e)
  have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
  rw [e1] at this
  exact this

theorem ValidLab.proof_pair {M₁ : LTyR I♭ Γ k} {M₂ : LTyR I♭ Γ k'} {t : RTm I♭ Γ l (.lab k)}
    {s : RTm I♭ Γ l (.lab k')} (ht : ValidLab m L t M₁) (hs : ValidLab m L s M₂) :
    ValidLab m L (.pair t s) (.prod M₁ M₂) := fun γ e => by
  cases e with
  | inl e =>
    have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
    rw [e1]
    exact ht γ e
  | inr e =>
    have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
    rw [e1]
    exact hs γ e

theorem ValidLab.proof_lam {A : S.Ty} {P : Assn I♭ (A :: Γ)} {r : RTm I♭ (A :: Γ) l .reg}
    (h : ValidReg m L.wk r P ε) : ValidLab m L (.lam r) (.arr A P ε) := fun γ a => by
  have := h (γ, a)
  rw [LTyR.post_wk, LTyR.fx_wk, supp_cons] at this
  exact this

theorem ValidReg.proof_app {A : S.Ty} {P : Assn I♭ (A :: Γ)} {t : RTm I♭ Γ l (.lab (.arr A))}
    (h : ValidLab m L t (.arr A P ε)) (v : Tm S .pure Γ A) :
    ValidReg m L (.app t v) (P.subst v) ε := fun γ => by
  have := h γ (I.val v γ)
  rw [Finset.union_eq_left.2 (supp_val v γ)] at this
  exact this

theorem ValidReg.proof_let_ {A : S.Ty} {P : Assn I♭ Γ} {v : Tm S .pure Γ A} {r : RTm I♭ (A :: Γ) l .reg}
    (h : ValidReg m L.wk r (P.wk.and (Assn.eqTop v)) ε) : ValidReg m L (.let_ v r) P ε :=
  fun γ => by
    have := h (γ, I.val v γ)
    rw [LTyR.post_wk, LTyR.fx_wk, supp_cons_val] at this
    exact this.mono fun w hw => ⟨hw, rfl⟩

theorem ValidReg.proof_letpair {A B : S.Ty} {P : Assn I♭ Γ} {v : Tm S .pure Γ (.prod A B)}
    {r : RTm I♭ (B :: A :: Γ) l .reg}
    (h : ValidReg m L.wk.wk r (P.wk.wk.and (Assn.pairTop v)) ε) :
    ValidReg m L (.letpair v r) P ε := fun γ => by
  have := h ((γ, (I.val v γ).1), (I.val v γ).2)
  rw [LTyR.post_wk, LTyR.post_wk, LTyR.fx_wk, LTyR.fx_wk] at this
  have e1 : supp (𝔸 := 𝔸) (((γ, (I.val v γ).1), (I.val v γ).2) : I.env (B :: A :: Γ)) =
      supp γ := by
    have h0 : supp (𝔸 := 𝔸) (((γ, (I.val v γ).1), (I.val v γ).2) : I.env (B :: A :: Γ)) =
        supp γ ∪ supp (I.val v γ).1 ∪ supp (I.val v γ).2 := by
      have := supp_cons (Γ := A :: Γ) (A := B) ((γ, (I.val v γ).1) : I.env (A :: Γ))
        (I.val v γ).2
      rw [supp_cons] at this
      exact this
    rw [h0, Finset.union_assoc]
    have h1 : supp (𝔸 := 𝔸) (I.val v γ).1 ∪ supp (I.val v γ).2 = supp (I.val v γ) :=
      (supp_prod _ _).symm
    rw [h1]
    exact Finset.union_eq_left.2 (supp_val v γ)
  rw [e1] at this
  exact this.mono fun w hw => ⟨hw, rfl⟩

theorem ValidReg.proof_case {A B : S.Ty} {P : Assn I♭ Γ} {v : Tm S .pure Γ (.sum A B)}
    {r₁ : RTm I♭ (A :: Γ) l .reg} {r₂ : RTm I♭ (B :: Γ) l .reg}
    (h₁ : ValidReg m L.wk r₁ (P.wk.and (Assn.inlTop v)) ε)
    (h₂ : ValidReg m L.wk r₂ (P.wk.and (Assn.inrTop v)) ε') :
    ValidReg m L (.case v r₁ r₂) P (ε.both ε') := fun γ => by
  have hs := supp_val v γ
  simp only [RTm.den]
  cases hv : I.val v γ with
  | inl a =>
    have := h₁ (γ, a)
    rw [LTyR.post_wk, LTyR.fx_wk, supp_cons] at this
    have e1 : supp (𝔸 := 𝔸) a ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inl a : I.ty (.sum A B)) = supp a := supp_inl a
      rwa [e2] at hs
    rw [Finset.union_eq_left.2 e1] at this
    exact (this.mono fun w hw => ⟨hw, hv⟩).sub (Fx.both_le_left _ _)
  | inr b =>
    have := h₂ (γ, b)
    rw [LTyR.post_wk, LTyR.fx_wk, supp_cons] at this
    have e1 : supp (𝔸 := 𝔸) b ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inr b : I.ty (.sum A B)) = supp b := supp_inr b
      rwa [e2] at hs
    rw [Finset.union_eq_left.2 e1] at this
    exact (this.mono fun w hw => ⟨hw, hv⟩).sub (Fx.both_le_right _ _)

theorem proof_holdsL_empty {X : Type} [Nominal 𝔸 X] (c : I.T X) (Q : Set (X × W)) (D₀ : Finset 𝔸)
    (e : X → Fx) : I.M.HoldsL m ε D₀ c ∅ Q e := by
  have := Machine.HoldsL.union (M := I.M) (m := m) (ε := ε) (D₀ := D₀) (c := c) (Q := Q) (e := e)
    (P := fun i : Empty => i.elim) fun i => i.elim
  exact this.mono fun w hw => hw.elim

theorem ValidLab.proof_sub {M M' : LTyR I♭ Γ k} {t : RTm I♭ Γ l (.lab k)} (h : ValidLab m L t M)
    (hM : M.Sub M') : ValidLab m L t M' := fun γ e => by
  by_cases hne : (M'.at γ e).Nonempty
  · exact ((h γ e).mono (hM.1 γ e)).sub (hM.2 γ e hne)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact proof_holdsL_empty _ _ _ _

theorem ValidLab.proof_meet {M M' : LTyR I♭ Γ k} {t : RTm I♭ Γ l (.lab k)} (h : ValidLab m L t M)
    (h' : ValidLab m L t M') : ValidLab m L t (M.meet M') := fun γ e => by
  rw [LTyR.at_meet, LTyR.fx_meet]
  have hb : ∀ b : Bool, I.M.HoldsL m ((M.fx e).both (M'.fx e)) (supp γ ∪ supp e) (t.den γ e)
      (cond b (M.at γ e) (M'.at γ e)) (L.post γ) L.fx := fun b => by
    cases b
    · exact (h' γ e).sub (Fx.both_le_right _ _)
    · exact (h γ e).sub (Fx.both_le_left _ _)
  exact (Machine.HoldsL.union hb).mono fun w hw =>
    hw.elim (fun h1 => ⟨true, h1⟩) fun h1 => ⟨false, h1⟩

theorem ValidReg.proof_or {P P' : Assn I♭ Γ} {r : RTm I♭ Γ l .reg} (h : ValidReg m L r P ε)
    (h' : ValidReg m L r P' ε) : ValidReg m L r (P.or P') ε := fun γ => by
  have hb : ∀ b : Bool, I.M.HoldsL m ε (supp γ) (r.den γ) (cond b (P.sat γ) (P'.sat γ))
      (L.post γ) L.fx := fun b => by
    cases b
    · exact h' γ
    · exact h γ
  exact (Machine.HoldsL.union hb).mono fun w hw =>
    hw.elim (fun h1 => ⟨true, h1⟩) fun h1 => ⟨false, h1⟩

theorem ValidReg.proof_seq {P : Assn I♭ Γ} {r : RTm I♭ Γ l .reg} (h : ValidReg m L r P ε) (δ : Fx) :
    ValidReg m (L.seq δ) r P (ε.both δ) := fun γ => by
  rw [LTyR.post_seq, LTyR.fx_seq]
  exact (h γ).seq δ

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

omit hI hW1 in
theorem ValidReg.proof_narrow {L' : LTyR I♭ Γ l} {P : Assn I♭ Γ} {r : RTm I♭ Γ l .reg}
    (h : ValidReg m L r P ε) (hL : L'.Sub L) : ValidReg m L' r P ε := fun γ =>
  (h γ).conseq_on (Machine.withGhost_equivariant hE)
    (L.supports_post γ) (L'.supports_post γ) L.fx_inv L'.fx_inv (le_refl _)
    (fun q hq => hL.1 γ q.1 hq) fun q hq => hL.2 γ q.1 ⟨q.2, hq⟩

omit hI hW1 in
theorem ValidLab.proof_narrow {L' : LTyR I♭ Γ l} {M : LTyR I♭ Γ k} {t : RTm I♭ Γ l (.lab k)}
    (h : ValidLab m L t M) (hL : L'.Sub L) : ValidLab m L' t M := fun γ e =>
  (h γ e).conseq_on (Machine.withGhost_equivariant hE)
    (L.supports_post γ) (L'.supports_post γ) L.fx_inv L'.fx_inv (le_refl _)
    (fun q hq => hL.1 γ q.1 hq) fun q hq => hL.2 γ q.1 ⟨q.2, hq⟩

theorem ValidReg.proof_slet {M : LTyR I♭ Γ k} {P : Assn I♭ Γ} {t : RTm I♭ Γ l (.lab k)}
    {r : RTm I♭ Γ k .reg} (ht : ValidLab m L t M) (hr : ValidReg m M r P ε) :
    ValidReg m L (.slet t r) P ε := fun γ =>
  Machine.HoldsL.bind (Machine.withGhost_equivariant hE) (Machine.withGhost_noInvent hI hW1) hW1
    (r.supports_den γ) (t.funSupports_den γ) (M.supports_post γ) (L.supports_post γ)
    M.fx_inv L.fx_inv (hr γ) fun x => ht γ x

theorem ValidLab.proof_slet {M : LTyR I♭ Γ k} {K : LTyR I♭ Γ k'} {t : RTm I♭ Γ l (.lab k)}
    {s : RTm I♭ Γ k (.lab k')} (ht : ValidLab m L t M) (hs : ValidLab m M s K) :
    ValidLab m L (.slet t s) K := fun γ e =>
  Machine.HoldsL.bind (Machine.withGhost_equivariant hE) (Machine.withGhost_noInvent hI hW1) hW1
    ((s.funSupports_den γ).apply e) (t.funSupports_den γ) (M.supports_post γ)
    (L.supports_post γ) M.fx_inv L.fx_inv (hs γ e)
    fun x => (ht γ x).monoD (by intro a; simp only [Finset.mem_union]; tauto)

theorem ValidLab.proof_fix {K : LTyR I♭ Γ k} {M : LTyR I♭ Γ k'} {s : RTm I♭ Γ l (.lab k)}
    {t : RTm I♭ Γ (.prod k k') (.lab k')} (hs : ValidLab .part L s K)
    (ht : ValidLab .part (.prod K M) t M) :
    ValidLab .part L (.fix s t) M := fun γ e => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  have hd := Machine.HoldsL.dagger hM hN hW1 (D₀ := supp γ) (c := t.den γ) (Q := K.post γ)
    (I := M.post γ) (e := K.fx) (eI := M.fx) (t.funSupports_den γ) (K.supports_post γ)
    (by rw [← LTyR.post_prod]; exact (LTyR.prod K M).supports_post γ) K.fx_inv M.fx_inv
    (fun x => by have := ht γ x; rwa [LTyR.post_prod, LTyR.fx_prod] at this) e
  show I.M.HoldsL .part (M.fx e) (supp γ ∪ supp e)
    (Tree.bind (Tree.dagger (t.den γ) e) (s.den γ)) (M.at γ e) (L.post γ) L.fx
  exact Machine.HoldsL.bind hM hN hW1 ((FunSupports.dagger (t.funSupports_den γ)).apply e)
    (s.funSupports_den γ) (K.supports_post γ) (L.supports_post γ) K.fx_inv L.fx_inv hd
    fun x => (hs γ x).monoD (by intro a; simp only [Finset.mem_union]; tauto)

omit hI in
theorem ValidLab.proof_eqEffect {M₀ M : LTyR I♭ Γ k} {t t' : RTm I♭ Γ l (.lab k)}
    (h : ValidLab m L t M₀) (hM : M₀.set Fx.none = M.set Fx.none) (hA : AgreeLab t t' M)
    (h' : ValidLab .part L t' M) : ValidLab m L t M := fun γ e => by
  have h0 := h γ e
  rw [LTyR.at_eq_of_set_eq hM] at h0
  exact h0.of_agree (Machine.withGhost_equivariant hE) hW1 (hA γ e) (h' γ e)

omit hI in
theorem ValidReg.proof_roInv {P : Assn I♭ Γ} {r : RTm I♭ Γ l .reg} (h : ValidReg m L r P ε)
    (hro : ε.ro) (F' F : Assn I♭ Γ) (δ : Fx) :
    ValidReg m (((L.and F').star F).seq δ) r ((P.and F').star F) (ε.both δ) := by
  refine ValidReg.proof_seq (fun γ => ?_) δ
  have h1 := (h γ).roInv (Machine.withGhost_equivariant hE)
    (L.supports_post γ) (F'.supports γ) L.fx_inv hro
  have e1 : {q : I.lab l × W | q ∈ L.post γ ∧ q.2 ∈ F'.sat γ} = (L.and F').post γ := by
    ext q
    show _ ↔ q.2 ∈ (L.and F').at γ q.1
    rw [LTyR.at_and]
    rfl
  rw [e1, ← LTyR.fx_and L F'] at h1
  rw [LTyR.post_star, LTyR.fx_star]
  exact h1.frame hW1 ((L.and F').supports_post γ) (F.supports γ) (L.and F').fx_inv

end Rules

end Ref

end SSA.Designated
