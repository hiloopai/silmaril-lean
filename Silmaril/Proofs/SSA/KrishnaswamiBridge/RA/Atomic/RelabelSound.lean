module

public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.RelabelSound.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/RelabelSound.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

section Ghost

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{0}} {Srt : Type}
  {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)]

variable {M₀ : Machine 𝔸 S₀ W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M₀ Mem)

theorem Over.proof_restrict_machT : (R.machT El).restrict (ghostIncl 𝔸 S₀ El W).withView = R.MR := by
  have hext : ∀ {M₁ M₂ : Machine 𝔸 (S₀.withView 𝔸) Mem}, M₁.step = M₂.step → M₁ = M₂ := by
    rintro ⟨s₁⟩ ⟨s₂⟩ h
    exact congrArg _ h
  refine hext (funext fun a => funext fun m => ?_)
  obtain ⟨k, arg⟩ := a
  have hid : ∀ o, Res.map (Machine.backOut (W := Mem) (ghostIncl 𝔸 S₀ El W).withView k)
      (Machine.backOut_smul (ghostIncl 𝔸 S₀ El W).withView k) o = o := fun o => by
    induction o using Res.ind with
    | h B x => rfl
  show (R.MR.step (⟨k, arg⟩ : (S₀.withView 𝔸).Act) m).map
      (fun O => Res.map (Machine.backOut (W := Mem) (ghostIncl 𝔸 S₀ El W).withView k)
        (Machine.backOut_smul (ghostIncl 𝔸 S₀ El W).withView k) '' O) =
    R.MR.step (⟨k, arg⟩ : (S₀.withView 𝔸).Act) m
  cases R.MR.step (⟨k, arg⟩ : (S₀.withView 𝔸).Act) m with
  | none => rfl
  | some O =>
    show some _ = some _
    congr 1
    ext o
    constructor
    · rintro ⟨o', ho', rfl⟩
      rw [hid]
      exact ho'
    · exact fun ho => ⟨o, ho, hid o⟩

variable {Fml : Type} [Nominal 𝔸 Fml] {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X]
  {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S₀).R X} {p : Part 𝔸 Mem Fml}

theorem Over.proof_rSafeD_ghost_iff :
    RSafeD (R.machT El) semR Q Sp D V
        (Tree.relabel (ghostIncl 𝔸 S₀ El W) ghostIncl_retBij c) p ↔
      RSafeD R.MR semR Q Sp D V c p := by
  rw [rSafeD_relabel_iff ghostIncl_retBij ghostIncl_inj, R.proof_restrict_machT]

end Ghost

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {semR₀ : RSem 𝔸 (Mem 𝔸) Fml} {Q₀ : RPostQ 𝔸 (Mem 𝔸) Fml X}
  {Sp₀ : RPostS 𝔸 (Mem 𝔸) Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X} {p₀ g₀ z₀ : Part 𝔸 (Mem 𝔸) Fml}

omit [Infinite 𝔸] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem proof_forget_inStage (c : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X) :
    Tree.forget (inStage c) = Tree.relabel₀ (inclA 𝔸) inclA_retBij (Tree.forget c) :=
  Tree.forget_relabel (inclA 𝔸) inclA_retBij c

private theorem stage_setup [Nonempty Fml] (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q₀ D₁ ⊆ Q₀ D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp₀ D₁ ⊆ Sp₀ D₂)
    (hs : RSafeD (RAV.mach 𝔸) semR₀ Q₀ Sp₀ D V c p₀) (hj : Join p₀ g₀ z₀) :
    (∀ D₁ D₂, D₁ ⊆ D₂ → stageQ PUnit Q₀ D₁ ⊆ stageQ PUnit Q₀ D₂) ∧
      (∀ D₁ D₂, D₁ ⊆ D₂ → stageS PUnit Sp₀ D₁ ⊆ stageS PUnit Sp₀ D₂) ∧
      Protocols.ASafe (stageSem PUnit semR₀) (fun _ _ => Classical.arbitrary Fml) (stageQ PUnit Q₀)
        (stageS PUnit Sp₀) D V (inStage c) (stagePart PUnit p₀) ∧
      Join (stagePart PUnit p₀) (stagePart PUnit g₀) (stagePart PUnit z₀) :=
  ⟨fun D₁ D₂ h _ hy => ⟨hy.1, hQ D₁ D₂ h hy.2⟩, fun D₁ D₂ h _ hy => ⟨hy.1, hSp D₁ D₂ h hy.2⟩,
    aSafe_inStage hQ hSp hs, join_liftPart.2 hj⟩

theorem proof_inStage_not_faults [Nonempty Fml] (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q₀ D₁ ⊆ Q₀ D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp₀ D₁ ⊆ Sp₀ D₂)
    (hs : RSafeD (RAV.mach 𝔸) semR₀ Q₀ Sp₀ D V c p₀) (hj : Join p₀ g₀ z₀)
    (hh : z₀.2.1 = FMap.empty) (hl : z₀.2.2.1 = FMap.empty) (hz : supp (𝔸 := 𝔸) z₀ ⊆ D) :
    ¬ RPoolFaults (mach 𝔸)
      (St.init (Tree.relabel₀ (inclA 𝔸) inclA_retBij (Tree.forget c)), Views.init V) z₀.1 := by
  obtain ⟨hQm, hSpm, hs', hj'⟩ := stage_setup hQ hSp hs hj
  rw [← proof_forget_inStage]
  exact Protocols.aSafe_not_faults hQm hSpm hs' hj' rfl hh hl
    (by rw [supp_liftPart]; exact hz)

theorem proof_inStage_exits [Nonempty Fml] (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q₀ D₁ ⊆ Q₀ D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp₀ D₁ ⊆ Sp₀ D₂)
    (hs : RSafeD (RAV.mach 𝔸) semR₀ Q₀ Sp₀ D V c p₀) (hj : Join p₀ g₀ z₀)
    (hh : z₀.2.1 = FMap.empty) (hl : z₀.2.2.1 = FMap.empty) (hz : supp (𝔸 := 𝔸) z₀ ⊆ D)
    {B : Finset 𝔸} {x : X} {V' : RA.View 𝔸} {m' : Mem 𝔸}
    (hx : RPoolExitsV (mach 𝔸)
      (St.init (Tree.relabel₀ (inclA 𝔸) inclA_retBij (Tree.forget c)), Views.init V) z₀.1
      B x V' m') :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (m₁ : Mem 𝔸) (D₁ : Finset 𝔸)
      (p₁ : Part 𝔸 (Mem 𝔸) Fml),
      Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧ D ⊆ D₁ ∧ (x₁, V₁, p₁) ∈ Q₀ D₁ := by
  obtain ⟨hQm, hSpm, hs', hj'⟩ := stage_setup hQ hSp hs hj
  rw [← proof_forget_inStage] at hx
  obtain ⟨B₁, x₁, V₁, m₁, D₁, p₁, he, hD, hp⟩ := aSafe_exits hQm hSpm hs' hj' rfl hh hl
    (by rw [supp_liftPart]; exact hz) hx
  exact ⟨B₁, x₁, V₁, m₁, D₁, dropPart p₁, he, hD, hp.2⟩

end Atomic

namespace Atomic

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sigD16} {l : Std.sigD16.LTy}
  {L : LTyRD16 (Std.thrD16 𝔸).parts Γ l}
  {den : (Std.modelD16 𝔸).env Γ → (Std.thrD16 𝔸).Tr ((Std.modelD16 𝔸).lab l)}
  {Pre : (Std.modelD16 𝔸).env Γ → Set (LPart 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml)}
  {γ : (Std.modelD16 𝔸).env Γ} {D : Finset 𝔸} {V : RA.View 𝔸}
  {q : LPart 𝔸 (Mem 𝔸) (Std.thrD16 𝔸).Fml}
  {c₁ : Tree (thrSigF 𝔸 (Std.thrD16 𝔸).Fml (Std.asigD16 𝔸)).R ((Std.modelD16 𝔸).lab l)}

theorem proof_rSafeD_of_rValidReg (hv : RValidReg (overT 𝔸) L den Pre) (hγ : supp γ ⊆ D)
    (hq : eraseL (overT 𝔸) q ∈ Pre γ) (hcur : (overT 𝔸).Cur V q.1.1)
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hqD : supp (𝔸 := 𝔸) q.1 ⊆ D)
    (hc : den γ = Tree.relabel
      (ghostIncl 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) ghostIncl_retBij c₁) :
    RSafeD (RAV.mach 𝔸) ((overT 𝔸).semUp (Std.thrD16 𝔸).sem)
      ((overT 𝔸).upQ fun _ => postDD16 L γ q.2)
      ((overT 𝔸).upS fun _ => (∅ : Set (Part 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml))) D V c₁ q.1 := by
  have h : RSafeD ((over 𝔸).machT (TyDen (Std.base 𝔸))) ((overT 𝔸).semUp (Std.thrD16 𝔸).sem)
      ((overT 𝔸).upQ fun _ => postDD16 L γ q.2)
      ((overT 𝔸).upS fun _ => (∅ : Set (Part 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml))) D V (den γ) q.1 :=
    hv γ D hγ V q hq hcur hV hqD
  rw [hc] at h
  exact (over 𝔸).proof_rSafeD_ghost_iff.1 h

variable {Fam : Type} [Nominal 𝔸 Fam]

variable {g₀ z₀ : Part 𝔸 (Mem 𝔸) (Std.thrD16 𝔸).Fml}

theorem RValidReg.proof_inStage_exits [Nonempty (Std.thrD16 𝔸).Fml]
    (hv : RValidReg (overT 𝔸) L den Pre) (hγ : supp γ ⊆ D)
    (hq : eraseL (overT 𝔸) q ∈ Pre γ) (hcur : (overT 𝔸).Cur V q.1.1)
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hqD : supp (𝔸 := 𝔸) q.1 ⊆ D)
    (hc : den γ = Tree.relabel
      (ghostIncl 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) ghostIncl_retBij c₁)
    (hj : Join q.1 g₀ z₀) (hh : z₀.2.1 = FMap.empty) (hl : z₀.2.2.1 = FMap.empty)
    (hz : supp (𝔸 := 𝔸) z₀ ⊆ D) {B : Finset 𝔸} {x : (Std.modelD16 𝔸).lab l} {V' : RA.View 𝔸}
    {m' : Mem 𝔸}
    (hx : RPoolExitsV (mach 𝔸)
      (St.init (Tree.relabel₀ (inclA 𝔸) inclA_retBij (Tree.forget c₁)), Views.init V) z₀.1
      B x V' m') :
    ∃ (B₁ : Finset 𝔸) (x₁ : (Std.modelD16 𝔸).lab l) (V₁ : RA.View 𝔸) (m₁ : Mem 𝔸)
      (p₁ : Part 𝔸 (Mem 𝔸) (Std.thrD16 𝔸).Fml),
      Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧
        (x₁, (overT 𝔸).eraseP p₁) ∈ postDD16 L γ q.2 ∧ (overT 𝔸).Cur V₁ p₁.1 := by
  obtain ⟨B₁, x₁, V₁, m₁, D₁, p₁, he, -, hp⟩ := Atomic.proof_inStage_exits
    (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
    (proof_rSafeD_of_rValidReg hv hγ hq hcur hV hqD hc) hj hh hl hz hx
  exact ⟨B₁, x₁, V₁, m₁, p₁, he, hp.1, hp.2⟩

end Atomic

end RAV

end SSA
