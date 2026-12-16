module

public import Silmaril.SSA.KrishnaswamiDesignations.RA.Typed.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Typed.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {Mem : Type}
  [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

theorem proof_forall_parts_iff {Pre : Set (LPart 𝔸 W T.Fml)} {D : Finset 𝔸}
    {A : RA.View 𝔸 → LPart 𝔸 Mem T.Fml → Prop} {B : LPart 𝔸 W T.Fml → Prop}
    (hAB : ∀ V q, R.Cur V q.1.1 → supp (𝔸 := 𝔸) V ⊆ D → supp (𝔸 := 𝔸) q.1 ⊆ D →
      (A V q ↔ B (eraseL R q))) :
    (∀ V q, eraseL R q ∈ Pre → R.Cur V q.1.1 → supp (𝔸 := 𝔸) V ⊆ D → supp (𝔸 := 𝔸) q.1 ⊆ D →
        A V q) ↔
      ∀ q ∈ Pre, supp (𝔸 := 𝔸) q.1 ⊆ D → B q := by
  constructor
  · intro h q hq hqD
    have hV : supp (𝔸 := 𝔸) (R.vlift q.1.1) ⊆ D :=
      ((R.supp_vlift q.1.1).trans (RAV.supp_fst_subset q.1)).trans hqD
    have hl : supp (𝔸 := 𝔸) (liftL R q).1 ⊆ D := by
      show supp (𝔸 := 𝔸) (R.liftP q.1) ⊆ D
      rw [R.supp_liftP]
      exact hqD
    have h1 := (hAB _ _ (R.cur_lift q.1.1) hV hl).1
      (h _ (liftL R q) (by rw [eraseL_liftL]; exact hq) (R.cur_lift q.1.1) hV hl)
    rwa [eraseL_liftL] at h1
  · intro h V q hq hc hV hqD
    exact (hAB V q hc hV hqD).2 (h _ hq ((R.supp_eraseP q.1).trans hqD))

section Sem

variable {l k : S.LTy} {L : LTyR T.parts Γ l}

private theorem hAB_part {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)} (V : RA.View 𝔸)
    (q : LPart 𝔸 Mem T.Fml) (hc : R.Cur V q.1.1) (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hq : supp (𝔸 := 𝔸) q.1 ⊆ D) :
    RSafeAt R L γ D V c q ↔ SafeAt L γ D c (eraseL R q) :=
  rSafeAt_iff R hc hV ((RAV.supp_fst_subset q.1).trans hq)

private theorem hAB_tot {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)} (V : RA.View 𝔸)
    (q : LPart 𝔸 Mem T.Fml) (hc : R.Cur V q.1.1) (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hq : supp (𝔸 := 𝔸) q.1 ⊆ D) :
    (∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O → RSafeAtT R L γ D V c q m O) ↔
      ∀ (m : WithTop ℕ) (O : Finset ℕ), (eraseL R q).2.Allows m O →
        SafeAtT L γ D c (eraseL R q) m O :=
  forall_congr' fun _ => forall_congr' fun _ => imp_congr Iff.rfl
    (rSafeAtT_iff R hc hV ((RAV.supp_fst_subset q.1).trans hq))

theorem proof_rValidReg_iff_sem {den : I.env Γ → T.Tr (I.lab l)}
    {Pre : I.env Γ → Set (LPart 𝔸 W T.Fml)} :
    RValidReg R L den Pre ↔ ∀ γ : I.env Γ, ∀ q ∈ Pre γ, ∀ D : Finset 𝔸, supp γ ⊆ D →
      supp (𝔸 := 𝔸) q.1 ⊆ D → SafeAt L γ D (den γ) q :=
  ⟨fun h γ q hq D hγ hqD => (proof_forall_parts_iff R (hAB_part R)).1 (h γ D hγ) q hq hqD,
    fun h γ D hγ => (proof_forall_parts_iff R (hAB_part R)).2 fun q hq hqD => h γ q hq D hγ hqD⟩

theorem proof_rValidLab_iff_sem {den : I.env Γ → I.lab k → T.Tr (I.lab l)}
    {Pre : I.env Γ → I.lab k → Set (LPart 𝔸 W T.Fml)} :
    RValidLab R L den Pre ↔ ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ Pre γ e, ∀ D : Finset 𝔸,
      supp γ ∪ supp e ⊆ D → supp (𝔸 := 𝔸) q.1 ⊆ D → SafeAt L γ D (den γ e) q :=
  ⟨fun h γ e q hq D hγ hqD => (proof_forall_parts_iff R (hAB_part R)).1 (h γ e D hγ) q hq hqD,
    fun h γ e D hγ => (proof_forall_parts_iff R (hAB_part R)).2 fun q hq hqD => h γ e q hq D hγ hqD⟩

theorem proof_rValidRegT_iff_sem {den : I.env Γ → T.Tr (I.lab l)}
    {Pre : I.env Γ → Set (LPart 𝔸 W T.Fml)} :
    RValidRegT R L den Pre ↔ ∀ γ : I.env Γ, ∀ q ∈ Pre γ, ∀ D : Finset 𝔸, supp γ ⊆ D →
      supp (𝔸 := 𝔸) q.1 ⊆ D → ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O →
      SafeAtT L γ D (den γ) q m O :=
  ⟨fun h γ q hq D hγ hqD => (proof_forall_parts_iff R
      (B := fun q => ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O →
        SafeAtT L γ D (den γ) q m O) (hAB_tot R)).1 (h γ D hγ) q hq hqD,
    fun h γ D hγ => (proof_forall_parts_iff R
      (B := fun q => ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O →
        SafeAtT L γ D (den γ) q m O) (hAB_tot R)).2 fun q hq hqD => h γ q hq D hγ hqD⟩

theorem proof_rValidLabT_iff_sem {den : I.env Γ → I.lab k → T.Tr (I.lab l)}
    {Pre : I.env Γ → I.lab k → Set (LPart 𝔸 W T.Fml)} :
    RValidLabT R L den Pre ↔ ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ Pre γ e, ∀ D : Finset 𝔸,
      supp γ ∪ supp e ⊆ D → supp (𝔸 := 𝔸) q.1 ⊆ D → ∀ (m : WithTop ℕ) (O : Finset ℕ),
      q.2.Allows m O → SafeAtT L γ D (den γ e) q m O :=
  ⟨fun h γ e q hq D hγ hqD => (proof_forall_parts_iff R
      (B := fun q => ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O →
        SafeAtT L γ D (den γ e) q m O) (hAB_tot R)).1 (h γ e D hγ) q hq hqD,
    fun h γ e D hγ => (proof_forall_parts_iff R
      (B := fun q => ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O →
        SafeAtT L γ D (den γ e) q m O) (hAB_tot R)).2 fun q hq hqD => h γ e q hq D hγ hqD⟩

theorem proof_rValidReg_iff {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} :
    RValidReg R L (fun γ => r.den γ) (fun γ => P.sat γ) ↔ CValidReg L r P :=
  proof_rValidReg_iff_sem R

theorem proof_rValidLab_iff {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} :
    RValidLab R L (fun γ e => t.den γ e) (fun γ e => M.at γ e) ↔ CValidLab L t M :=
  proof_rValidLab_iff_sem R

theorem proof_rValidRegT_iff {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} :
    RValidRegT R L (fun γ => r.den γ) (fun γ => P.sat γ) ↔ CValidRegT L r P :=
  proof_rValidRegT_iff_sem R

theorem proof_rValidLabT_iff {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} :
    RValidLabT R L (fun γ e => t.den γ e) (fun γ e => M.at γ e) ↔ CValidLabT L t M :=
  proof_rValidLabT_iff_sem R

end Sem

variable {𝓔 : CEffAlg T}

theorem CJudg.proof_rSafe_iff (j : CJudg T 𝓔) : CJudg.RSafe R j ↔ j.Safe := by
  cases j with
  | reg μ L r P ε =>
    cases μ with
    | part => exact proof_rValidReg_iff R
    | tot => exact proof_rValidRegT_iff R
  | lab μ L t M =>
    cases μ with
    | part => exact proof_rValidLab_iff R
    | tot => exact proof_rValidLabT_iff R
  | eqReg b L r r' P => exact and_congr (proof_rValidReg_iff R) (proof_rValidReg_iff R)
  | eqLab b L t t' M => exact and_congr (proof_rValidLab_iff R) (proof_rValidLab_iff R)

end Ref

end SSA.Designated
