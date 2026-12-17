module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Thread.PoolTotBelow.Defs

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Thread/PoolTotBelow.lean
   Revision 18441d559317ae12b4923737e10daf7ca64b1f30. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}

theorem _root_.SSA.Machine.SafeDTotRev.proof_validRuns {tot : Prop}
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂) (hSp : ∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp O D₂)
    (h : M.SafeDTotRev tot sem lvl Q Sp D c p m O) :
    ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'}) (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D c
      p :=
  Machine.SafeDRev.validRuns (Q := fun D' => {y : X × Part 𝔸 W Fml | ∃ O', y ∈ Q O' D'})
    (Sp := fun D' => {r : Part 𝔸 W Fml | ∃ O', r ∈ Sp O' D'})
    (fun _ _ h12 _ hy => hy.imp fun O' hy => hQ O' _ _ h12 hy)
    (fun _ _ h12 _ hy => hy.imp fun O' hy => hSp O' _ _ h12 hy) h.safeD

theorem TotBelow.proof_of_safeDTot (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂)
    (h : M.SafeDTotRev True sem lvl Q (fun _ _ => ∅) D c p m O) : TotBelow M sem lvl Q D c p m O :=
  ⟨D, c, subset_rfl,
    LeR.refl ((h.proof_validRuns hQ fun _ _ _ _ => subset_rfl).conseq (fun _ _ _ => trivial)
      fun _ r (hr : ∃ _ : Finset ℕ, r ∈ (∅ : Set (Part 𝔸 W Fml))) => hr.choose_spec.elim), h⟩

theorem TotBelow.proof_of_le (hle : LeRet M sem D c' c p) (h : TotBelow M sem lvl Q D c p m O) :
    TotBelow M sem lvl Q D c' p m O := by
  obtain ⟨D₁, w, hD, hw, ht⟩ := h
  exact ⟨D₁, w, hD, (hle.mono hD).trans hw, ht⟩

theorem TotClBelow.proof_mono {R R' : SafeRelDT 𝔸 S W Fml X}
    (hR : ∀ Q Sp D c p m O, R Q Sp D c p m O → R' Q Sp D c p m O)
    (h : TotClBelow M sem R Q Sp D c p m O) : TotClBelow M sem R' Q Sp D c p m O := by
  obtain ⟨Y, i, c₀, c₀', k, D₁, hc, hD, hk, hle, hR'⟩ := h
  exact ⟨Y, i, c₀, c₀', k, D₁, hc, hD, hk, hle, hR _ _ _ _ _ _ _ hR'⟩

theorem proof_totClO_iff {α : Ordinal.{u}} : TotClO M sem lvl α Q Sp D c p m O ↔
    ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'}) (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D c
        p ∧
      ∃ β, β < α ∧ (M.SafeDTFRev True sem lvl (TotClO M sem lvl β) Q Sp D c p m O ∨
        TotClBelow M sem (TotClO M sem lvl β) Q Sp D c p m O) := by
  rw [TotClO]
  simp only [exists_prop, TotClBelow]

theorem TotClO.proof_mono_rank {α α' : Ordinal.{u}} (h : α ≤ α')
    (hs : TotClO M sem lvl α Q Sp D c p m O) : TotClO M sem lvl α' Q Sp D c p m O := by
  obtain ⟨hv, β, hβ, hF⟩ := proof_totClO_iff.1 hs
  exact proof_totClO_iff.2 ⟨hv, β, hβ.trans_le h, hF⟩

theorem TotCl.proof_validRuns (h : TotCl M sem lvl Q Sp D c p m O) :
    ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'}) (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D c
      p := by
  obtain ⟨α, hα⟩ := h
  exact (proof_totClO_iff.1 hα).1

theorem TotCl.proof_unfold (h : TotCl M sem lvl Q Sp D c p m O) :
    M.SafeDTFRev True sem lvl (TotCl M sem lvl) Q Sp D c p m O ∨
      TotClBelow M sem (TotCl M sem lvl) Q Sp D c p m O := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨-, β, -, hF⟩ := proof_totClO_iff.1 hα
  exact hF.imp (fun h => h.mono fun _ _ _ _ _ _ _ h => ⟨β, h⟩)
    fun h => h.proof_mono fun _ _ _ _ _ _ _ h => ⟨β, h⟩

theorem proof_totCl_stage (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (lvl : Fml → ℕ)
    (X : Type u) [Nominal 𝔸 X] :
    ∃ α : Ordinal.{u}, ∀ (Q : PostT 𝔸 W Fml X) Sp D c p m O,
      TotCl M sem lvl Q Sp D c p m O → TotClO M sem lvl α Q Sp D c p m O := by
  let rk : PostT 𝔸 W Fml X × PostP 𝔸 W Fml × Finset 𝔸 × Tree (thrSigF 𝔸 Fml S).R X ×
      Part 𝔸 W Fml × WithTop ℕ × Finset ℕ → Ordinal.{u} := fun y =>
    sInf {α | TotClO M sem lvl α y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
      y.2.2.2.2.2.2}
  refine ⟨⨆ y, rk y, ?_⟩
  rintro Q Sp D c p m O ⟨α, hα⟩
  have h1 : TotClO M sem lvl (rk (Q, Sp, D, c, p, m, O)) Q Sp D c p m O :=
    csInf_mem (s := {α | TotClO M sem lvl α Q Sp D c p m O}) ⟨α, hα⟩
  exact h1.proof_mono_rank (Ordinal.le_iSup rk _)

theorem TotCl.proof_step
    (hv : ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'})
      (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D c p)
    (h : M.SafeDTFRev True sem lvl (TotCl M sem lvl) Q Sp D c p m O) :
    TotCl M sem lvl Q Sp D c p m O := by
  obtain ⟨α, hα⟩ := proof_totCl_stage M sem lvl X
  exact ⟨Order.succ α, proof_totClO_iff.2 ⟨hv, α, Order.lt_succ _, Or.inl (h.mono hα)⟩⟩

theorem TotCl.proof_below {Y : Type u} [Nominal 𝔸 Y] {c₀ c₀' : Tree (thrSigF 𝔸 Fml S).R Y}
    {k : Y → Tree (thrSigF 𝔸 Fml S).R X} {D₁ : Finset 𝔸}
    (hv : ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'})
      (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D (c₀.bind k) p)
    (hD : D ⊆ D₁) (hk : FunSupports (↑D₁ : Set 𝔸) k) (hle : LeRet M sem D₁ c₀ c₀' p)
    (h : TotCl M sem lvl Q Sp D₁ (c₀'.bind k) p m O) :
    TotCl M sem lvl Q Sp D (c₀.bind k) p m O := by
  obtain ⟨α, hα⟩ := h
  exact ⟨Order.succ α, proof_totClO_iff.2 ⟨hv, α, Order.lt_succ _,
    Or.inr ⟨Y, inferInstance, c₀, c₀', k, D₁, rfl, hD, hk, hle, hα⟩⟩⟩

theorem TotCl.proof_of_le {D₁ : Finset 𝔸}
    (hv : ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'})
      (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D c' p)
    (hD : D ⊆ D₁) (hle : LeRet M sem D₁ c' c p) (h : TotCl M sem lvl Q Sp D₁ c p m O) :
    TotCl M sem lvl Q Sp D c' p m O := by
  have h1 := TotCl.proof_below (k := Tree.ret) (c₀ := c') (c₀' := c) (D := D)
    (by rwa [Tree.bind_ret]) hD (fun π _ x => Tree.smul_ret π x) hle (by rwa [Tree.bind_ret])
  rwa [Tree.bind_ret] at h1

theorem TotCl.proof_induction {P : SafeRelDT 𝔸 S W Fml X}
    (hstep : ∀ Q Sp D c p m O,
      ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'}) (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D
        c p →
      M.SafeDTFRev True sem lvl
        (fun Q Sp D c p m O => TotCl M sem lvl Q Sp D c p m O ∧ P Q Sp D c p m O) Q Sp D c p m O →
      P Q Sp D c p m O)
    (hbelow : ∀ Q Sp D c p m O,
      ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'}) (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D
        c p →
      TotClBelow M sem
        (fun Q Sp D c p m O => TotCl M sem lvl Q Sp D c p m O ∧ P Q Sp D c p m O) Q Sp D c p m O →
      P Q Sp D c p m O)
    (hs : TotCl M sem lvl Q Sp D c p m O) : P Q Sp D c p m O := by
  obtain ⟨α, hα⟩ := hs
  induction α using WellFoundedLT.induction generalizing Q Sp D c p m O with
  | _ α ih =>
    obtain ⟨hv, β, hβ, hF⟩ := proof_totClO_iff.1 hα
    rcases hF with hF | hF
    · exact hstep _ _ _ _ _ _ _ hv (hF.mono fun _ _ _ _ _ _ _ h => ⟨⟨β, h⟩, ih β hβ h⟩)
    · exact hbelow _ _ _ _ _ _ _ hv (hF.proof_mono fun _ _ _ _ _ _ _ h => ⟨⟨β, h⟩, ih β hβ h⟩)

theorem TotCl.proof_of_safeDTot (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂)
    (hSp : ∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp O D₂)
    (h : M.SafeDTotRev True sem lvl Q Sp D c p m O) : TotCl M sem lvl Q Sp D c p m O := by
  refine Machine.SafeDTotRev.induction
    (P := fun Q Sp D c p m O => (∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂) →
      (∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp O D₂) → TotCl M sem lvl Q Sp D c p m O) ?_ h hQ hSp
  intro Q Sp D c p m O hF hQ hSp
  have ht : M.SafeDTotRev True sem lvl Q Sp D c p m O :=
    Machine.SafeDTotRev.fold (hF.mono fun _ _ _ _ _ _ _ h => h.1)
  have hv := ht.proof_validRuns hQ hSp
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact (hF.bot rfl trivial).elim
  · exact TotCl.proof_step hv (Machine.safeDTF_retRev hF.sup (hF.ret x rfl))
  · exact TotCl.proof_step hv (hF.node_map hF.sup id (fun _ _ _ _ _ h => h.2 hQ hSp)
      fun _ _ _ _ _ h => h.2 (fun _ _ _ _ => subset_rfl) fun _ _ _ _ => subset_rfl)

theorem TotBelow.proof_totCl (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂)
    (hv : ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'}) (fun _ => ∅) D c p)
    (h : TotBelow M sem lvl Q D c p m O) : TotCl M sem lvl Q (fun _ _ => ∅) D c p m O := by
  obtain ⟨D₁, w, hD, hw, ht⟩ := h
  exact TotCl.proof_of_le (hv.conseq (fun _ => subset_rfl) fun _ _ hr => hr.elim) hD hw
    (TotCl.proof_of_safeDTot hQ (fun _ _ _ _ => subset_rfl) ht)

end SC.Pool

end SSA
