module

public import Silmaril.SSA.KrishnaswamiPermRuns.Thread.EffRSmul.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffR.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Term.Thms

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Thread/EffRSmul.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1.
   See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/krishnaswami-det-runs-thread.md. -/

public section

universe u

namespace SSA.V4b3f8f5b.SC.Pool

open Nom SepAlg
open _root_.SSA.Pool hiding DetR UnitR
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
variable {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem DetR.proof_smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (h : DetR M sem D c p) :
    DetR M sem (D.map π.toEmbedding) (π • c) (π • p) := by
  have hmap : ∀ {D₁ D₂ : Finset 𝔸}, D₁ ⊆ D₂ → D₁.map π.toEmbedding ⊆ D₂.map π.toEmbedding :=
    fun h => Finset.map_subset_map.2 h
  have hinv : ∀ {D₁ D₂ : Finset 𝔸}, D₁.map π.toEmbedding ⊆ D₂ → D₁ ⊆ D₂.map π⁻¹.toEmbedding :=
    fun {D₁ D₂} h => by
      have := Finset.map_subset_map (f := π⁻¹.toEmbedding).2 h
      rwa [FinPerm.map_map_inv] at this
  have hfun : ∀ {Z Y : Type u} [Nominal 𝔸 Z] [MulAction (FinPerm 𝔸) Y] {sd : Finset 𝔸}
      {κ : Z → Y}, FunSupports (↑sd : Set 𝔸) κ →
      FunSupports (↑(sd.map π.toEmbedding) : Set 𝔸) (fun z => π • κ (π⁻¹ • z)) := by
    intro Z Y _ _ sd κ hκ τ hτ z
    have hτ' : ∀ a ∈ (↑sd : Set 𝔸), (π⁻¹ * τ * π) a = a := fun a ha => by
      have := hτ (π a) (Finset.mem_coe.2 (FinPerm.mem_map.2 (by
        rw [FinPerm.inv_apply_self]; exact Finset.mem_coe.1 ha)))
      show π⁻¹ (τ (π a)) = a
      rw [this, FinPerm.inv_apply_self]
    have h1 := hκ (π⁻¹ * τ * π) hτ' (π⁻¹ • z)
    have e : (π⁻¹ * τ * π) • π⁻¹ • z = π⁻¹ • τ • z := by
      rw [mul_smul, mul_smul, smul_inv_smul]
    rw [e] at h1
    show τ • π • κ (π⁻¹ • z) = π • κ (π⁻¹ • τ • z)
    rw [← h1, mul_smul, mul_smul, smul_inv_smul]
  have hsupret : ∀ {Z : Type u} [Nominal 𝔸 Z] {D' : Finset 𝔸} {z : Z},
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
      Supports (↑(D'.map π⁻¹.toEmbedding) : Set 𝔸)
        (Tree.ret (π⁻¹ • z) : Tree (thrSigF 𝔸 Fml S).R Z) := by
    intro Z _ D' z hz
    have := supports_map_smul π⁻¹ hz
    rwa [Tree.smul_ret] at this
  induction h with
  | thr c₀ hD hs hdet hle =>
    refine .thr (π • c₀) (hmap hD) (supports_map_smul π hs)
      (Machine.psiDet_smul (D := ∅) hE π hdet) ?_
    have h1 := LeRet.smul hE hsem π hle
    rwa [Tree.smul_thrF] at h1
  | @seq X Z _ _ D D₁ sd c p u κ Mid hD hκ hsd hv _ _ hle ihu ihk =>
    refine .seq (π • u) (fun z => π • κ (π⁻¹ • z))
      (fun D' => {y | π⁻¹ • y ∈ Mid (D'.map π⁻¹.toEmbedding)}) (hmap hD) (hfun hκ) (hmap hsd)
      (ValidRuns.smul (Sp := fun _ => ∅) hE hsem π (fun D' y hy => ?_) (fun _ _ hr => hr.elim) hv) ihu
      (fun D' z r hDD hz hr hm => ?_) ?_
    · show π⁻¹ • π • y ∈ Mid ((D'.map π.toEmbedding).map π⁻¹.toEmbedding)
      rwa [inv_smul_smul, FinPerm.map_map_inv]
    · obtain ⟨D'', hD'', hm⟩ := hm
      have h1 := ihk (D'.map π⁻¹.toEmbedding) (π⁻¹ • z) (π⁻¹ • r) (hinv hDD) (hsupret hz)
        (by
          rw [← Nom.map_supp]
          exact Finset.map_subset_map.2 hr)
        ⟨D''.map π⁻¹.toEmbedding, Finset.map_subset_map.2 hD'', hm⟩
      rwa [FinPerm.map_inv_map, smul_inv_smul] at h1
    · have h1 := LeRet.smul hE hsem π hle
      rwa [Tree.smul_bind] at h1
  | @loop X A _ _ D D₁ sd c p b J a hD hJ hb hsd hv _ ha hm hle ih =>
    have hbb : ∀ x : A, π • b x = (fun z => π • b (π⁻¹ • z)) (π • x) := fun x => by
      show π • b x = π • b (π⁻¹ • π • x)
      rw [inv_smul_smul]
    refine .loop (fun z => π • b (π⁻¹ • z))
      (fun D' => {y | π⁻¹ • y ∈ J (D'.map π⁻¹.toEmbedding)}) (π • a) (hmap hD)
      (fun D₂ D₃ h23 y hy => hJ _ _ (Finset.map_subset_map.2 h23) hy) (hfun hb) (hmap hsd)
      (fun D' a' r hs ha' hm' => ?_) (fun D' a' r hs ha' hm' => ?_) ?_ ?_ ?_
    · have h1 := ValidRuns.smul (Sp := fun _ => ∅) hE hsem π
        (Post' := fun D' => sumPost (Set.univ : Set (X × Part 𝔸 W Fml))
          {y | π⁻¹ • y ∈ J (D'.map π⁻¹.toEmbedding)}) (Sp' := fun _ => ∅)
        (fun D'' y hy => ?_) (fun _ _ hr => hr.elim)
        (hv (D'.map π⁻¹.toEmbedding) (π⁻¹ • a') (π⁻¹ • r) (hinv hs) (hsupret ha') hm')
      · rwa [FinPerm.map_inv_map, smul_inv_smul] at h1
      · obtain ⟨z, r₂⟩ := y
        cases z with
        | inl x => exact trivial
        | inr a'' =>
          show π⁻¹ • (π • a'', π • r₂) ∈ J ((D''.map π.toEmbedding).map π⁻¹.toEmbedding)
          rw [FinPerm.map_map_inv]
          show (π⁻¹ • π • a'', π⁻¹ • π • r₂) ∈ J D''
          rw [inv_smul_smul, inv_smul_smul]
          exact hy
    · have h1 := ih (D'.map π⁻¹.toEmbedding) (π⁻¹ • a') (π⁻¹ • r) (hinv hs) (hsupret ha') hm'
      rwa [FinPerm.map_inv_map, smul_inv_smul] at h1
    · have := supports_map_smul π ha
      rwa [Tree.smul_ret] at this
    · show π⁻¹ • (π • a, π • p) ∈ J ((D₁.map π.toEmbedding).map π⁻¹.toEmbedding)
      rw [FinPerm.map_map_inv]
      show (π⁻¹ • π • a, π⁻¹ • π • p) ∈ J D₁
      rw [inv_smul_smul, inv_smul_smul]
      exact hm
    · have h1 := LeRet.smul hE hsem π hle
      rwa [Tree.smul_dagger (c' := fun z => π • b (π⁻¹ • z)) π hbb a] at h1

theorem UnitR.proof_smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {ϖ : Pred} (h : UnitR M sem ϖ D c p) :
    UnitR M sem ϖ (D.map π.toEmbedding) (π • c) (π • p) := by
  cases ϖ
  · exact RoR.smul hE hsem π h
  · exact DetR.proof_smul hE hsem π h
  · exact NbR.smul (Sp := fun _ => ∅) hE hsem π (fun _ _ hr => hr.elim) h

end SSA.V4b3f8f5b.SC.Pool
