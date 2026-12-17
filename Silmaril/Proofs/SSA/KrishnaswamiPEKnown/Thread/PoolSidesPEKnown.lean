module

public import Silmaril.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEKnown.Defs
public import Silmaril.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEFalse.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEKnown.lean
   Revision eacde6ef2bf24484bb990e54ee63f9546111c73c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Veacde6ef.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.V710257e1.SC.Pool (SafeActs)
open _root_.SSA.SC.Pool.Script (Mv)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

theorem FinPerm.proof_map_map_perm
    {𝔸 : Type u} [DecidableEq 𝔸]
    (π ρ : FinPerm 𝔸) (B : Finset 𝔸) :
    (B.map ρ.toEmbedding).map π.toEmbedding = B.map (π * ρ).toEmbedding := by
  rw [Finset.map_map]
  rfl

namespace Script

variable {G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)}

omit [Infinite 𝔸] in
theorem Mv.proof_conj {q q' : SHist 𝔸 W Fml X} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
    (h : Mv G H q B N l acc q') (π : FinPerm 𝔸) :
    Mv (G.map π.toEmbedding) (π • H) (π • q) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l)
      acc (π • q') := by
  obtain ⟨r, rfl, rfl, hBN, rfl, rfl, π₀, hπ₀, h, hh, e⟩ := h
  refine ⟨π • r, SHist.smul_snoc π q r, rfl, Finset.map_subset_map.2 hBN, rfl, rfl,
    π * π₀ * π⁻¹, fun a ha => ?_, π • h, Set.smul_mem_smul_set hh, ?_⟩
  · rw [FinPerm.mem_map] at ha
    simp only [FinPerm.mul_apply]
    rw [hπ₀ _ ha, FinPerm.apply_inv_self]
  · rw [e, mul_smul, mul_smul, inv_smul_smul]

omit [Infinite 𝔸] in
theorem Mv.proof_conj_iff {q q' : SHist 𝔸 W Fml X} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
    (π : FinPerm 𝔸) :
    Mv (G.map π.toEmbedding) (π • H) (π • q) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l)
      acc (π • q') ↔ Mv G H q B N l acc q' := by
  refine ⟨fun h => ?_, fun h => Mv.proof_conj h π⟩
  have h1 := Mv.proof_conj h π⁻¹
  rwa [FinPerm.map_map_inv, FinPerm.map_map_inv, FinPerm.map_map_inv, inv_smul_smul, inv_smul_smul,
    inv_smul_smul, smul_smul, inv_mul_cancel, one_smul] at h1

omit [Infinite 𝔸] in
theorem Mv.proof_conj_of {q q' : SHist 𝔸 W Fml X} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
    (π : FinPerm 𝔸) (h : Mv (G.map π.toEmbedding) (π • H) q B N l acc q') :
    Mv G H (π⁻¹ • q) (B.map π⁻¹.toEmbedding) (N.map π⁻¹.toEmbedding) (π⁻¹ • l) acc (π⁻¹ • q') := by
  rw [← Mv.proof_conj_iff π, smul_inv_smul, smul_inv_smul, smul_inv_smul, FinPerm.map_inv_map,
    FinPerm.map_inv_map]
  exact h

end Script

theorem Env.Named.proof_script_conj {G D : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)}
    (hN : (Env.script G H).Named D) (π : FinPerm 𝔸) :
    (Env.script (G.map π.toEmbedding) (π • H)).Named (D.map π.toEmbedding) where
  part ρ _ q := SHist.part_smul ρ q
  move ρ hρ q B N l acc q' hm := by
    have hm' := Script.Mv.proof_conj_of π hm
    have hρ' : ∀ a ∈ D, (π⁻¹ * ρ * π) a = a := fun a ha => by
      simp only [FinPerm.mul_apply]
      rw [hρ (π a) (by rw [FinPerm.mem_map, FinPerm.inv_apply_self]; exact ha),
        FinPerm.inv_apply_self]
    have h2 := hN.move (π⁻¹ * ρ * π) hρ' _ _ _ _ _ _ hm'
    have h3 := Script.Mv.proof_conj h2 π
    have key : π * (π⁻¹ * ρ * π) * π⁻¹ = ρ := by simp [mul_assoc]
    have eq : ∀ x : SHist 𝔸 W Fml X, π • (π⁻¹ * ρ * π) • π⁻¹ • x = ρ • x := fun x => by
      rw [smul_smul, smul_smul, key]
    have el : π • (π⁻¹ * ρ * π) • π⁻¹ • l = ρ • l := by rw [smul_smul, smul_smul, key]
    have eB : ∀ B : Finset 𝔸, ((B.map π⁻¹.toEmbedding).map (π⁻¹ * ρ * π).toEmbedding).map
        π.toEmbedding = B.map ρ.toEmbedding := fun B => by
      rw [FinPerm.proof_map_map_perm, FinPerm.proof_map_map_perm]
      have : π * (π⁻¹ * ρ * π) * π⁻¹ = ρ := key
      simp only [mul_assoc] at this ⊢
      rw [this]
    erw [eq, eq, el, eB, eB] at h3
    exact h3
  known _ _ _ _ _ _ h := Script.Mv.known h
  made s q B N l acc q' hDs hq hm := by
    have hm' := Script.Mv.proof_conj_of π hm
    have hDs' : D ⊆ s.map π⁻¹.toEmbedding := fun a ha => by
      rw [FinPerm.mem_map, inv_inv]
      exact hDs (by rw [FinPerm.mem_map, FinPerm.inv_apply_self]; exact ha)
    have hq' : Supports (↑(s.map π⁻¹.toEmbedding) : Set 𝔸) (π⁻¹ • q) := by
      rw [Finset.coe_map]
      exact hq.smul π⁻¹
    obtain ⟨h1, h2⟩ := hN.made _ _ _ _ _ _ _ hDs' hq' hm'
    have e : (π '' ↑((s.map π⁻¹.toEmbedding) ∪ B.map π⁻¹.toEmbedding ∪ (π⁻¹ • l).given) : Set 𝔸)
        = ↑(s ∪ B ∪ l.given) := by
      rw [MvLbl.given_smul, ← Finset.map_union, ← Finset.map_union]
      have := Finset.coe_map π.toEmbedding ((s ∪ B ∪ l.given).map π⁻¹.toEmbedding)
      rw [FinPerm.map_inv_map] at this
      exact this.symm
    have h1' := h1.smul π
    have h2' := h2.smul π
    rw [e] at h1' h2'
    rw [smul_inv_smul] at h2'
    erw [smul_inv_smul] at h1'
    exact ⟨h1', h2'⟩
  fresh q B N l acc q' hm := by
    have h1 := hN.fresh _ _ _ _ _ _ (Script.Mv.proof_conj_of π hm)
    rw [MvLbl.made_smul] at h1
    have h2 := Finset.map_subset_map (f := π.toEmbedding) |>.2 h1
    rwa [FinPerm.map_inv_map, FinPerm.map_inv_map] at h2

end SSA.Veacde6ef.SC.Pool
