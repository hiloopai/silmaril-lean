module

public import Silmaril.SSA.SignatureRestriction.Pool.Thms

/-! Neel Krishnaswami's four open-pool observations under a change of signature. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {𝔸 W F X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 F] {S U : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij)
  {M : Machine 𝔸 U W} {sem : F → Set (Part 𝔸 W F)}

variable {E : Pool.Env 𝔸 W F X} {D : Finset 𝔸} {σ δ : Cfg 𝔸 S W F X}
  {τ : Cfg 𝔸 U W F X} {q r : E.Q}

theorem sim : Sys.Sim (sys (M.restrict f) sem E) (sys M sem E)
    (fun s t => (s.1, pool hf s.2.1, s.2.2) = t) := by
  constructor
  · rintro _ _ _ rfl ⟨h, st, hd⟩
    exact ⟨_, .mk ((fitsAt_iff hf).mpr h) (step hf st) hd, rfl⟩
  · rintro _ _ b _ rfl ⟨h, e, mv, h', hd⟩
    exact ⟨b, _, .mk ((fitsAt_iff hf).mpr h) e (move hf mv) ((fits_iff hf).mpr h') hd, id, rfl⟩
  · rintro _ _ rfl h
    exact (atBot_iff hf).mpr h

theorem sim_back : Sys.Sim (sys M sem E) (sys (M.restrict f) sem E)
    (fun t s => (s.1, pool hf s.2.1, s.2.2) = t) := by
  constructor
  · rintro _ ⟨D, σ, q⟩ _ rfl ⟨h, st, hd⟩
    obtain ⟨δ, st', rfl⟩ := step_back hf st
    exact ⟨_, .mk ((fitsAt_iff hf).mp h) st' hd, rfl⟩
  · rintro _ ⟨D, σ, q⟩ b _ rfl ⟨h, e, mv, h', hd⟩
    obtain ⟨δ, mv', rfl⟩ := move_back hf mv
    exact ⟨b, _, .mk ((fitsAt_iff hf).mp h) e mv' ((fits_iff hf).mp h') hd, id, rfl⟩
  · rintro _ _ rfl h
    exact (atBot_iff hf).mp h

theorem reach_iff {D' : Finset 𝔸} :
    (sys M sem E).Reach (D, pool hf σ, q) (D', τ, r) ↔
      ∃ δ, (sys (M.restrict f) sem E).Reach (D, σ, q) (D', δ, r) ∧ pool hf δ = τ := by
  constructor
  · intro h
    obtain ⟨⟨A, δ, s⟩, hr, he⟩ := (sim_back hf).reach (v := (D, σ, q)) rfl h
    change (A, pool hf δ, s) = (D', τ, r) at he
    obtain ⟨rfl, eq⟩ := Prod.mk.inj he
    obtain ⟨eq', rfl⟩ := Prod.mk.inj eq
    exact ⟨δ, hr, eq'⟩
  · rintro ⟨δ, hr, rfl⟩
    obtain ⟨_, h, rfl⟩ := (sim hf).reach rfl hr
    exact h

/-- Every target endpoint comes from an empty source pool. -/
theorem ends_image : Ends M sem E D (pool hf σ) q τ r ↔
    ∃ δ, Ends (M.restrict f) sem E D σ q δ r ∧ pool hf δ = τ := by
  constructor
  · rintro ⟨he, A, h⟩
    obtain ⟨δ, hr, rfl⟩ := (reach_iff hf).mp h
    exact ⟨δ, ⟨he, A, hr⟩, rfl⟩
  · rintro ⟨δ, ⟨he, A, h⟩, rfl⟩
    exact ⟨he, A, (reach_iff hf).mpr ⟨δ, h, rfl⟩⟩

theorem ends_iff : Ends M sem E D (pool hf σ) q (pool hf δ) r ↔
    Ends (M.restrict f) sem E D σ q δ r := by
  rw [ends_image]
  constructor
  · rintro ⟨_, h, he⟩
    exact empty_inj hf h.1 he ▸ h
  · exact fun h => ⟨δ, h, rfl⟩

theorem covers_iff : Covers M sem E D (pool hf σ) q r ↔ Covers (M.restrict f) sem E D σ q r := by
  constructor
  · rintro ⟨A, τ, h⟩
    obtain ⟨δ, hr, _⟩ := (reach_iff hf).mp h
    exact ⟨A, δ, hr⟩
  · rintro ⟨A, δ, h⟩
    exact ⟨A, _, (reach_iff hf).mpr ⟨δ, h, rfl⟩⟩

theorem divAt_iff : DivAt M sem E D (pool hf σ) q r ↔ DivAt (M.restrict f) sem E D σ q r := by
  constructor
  · rintro ⟨A, τ, h, hd⟩
    obtain ⟨δ, hr, rfl⟩ := (reach_iff hf).mp h
    exact ⟨A, δ, hr, (sim_back hf).div rfl hd⟩
  · rintro ⟨A, δ, h, hd⟩
    exact ⟨A, pool hf δ, (reach_iff hf).mpr ⟨δ, h, rfl⟩, (sim hf).div rfl hd⟩

theorem infs_iff : Infs M sem E D (pool hf σ) q ↔ Infs (M.restrict f) sem E D σ q := by
  exact ⟨fun h => (sim_back hf).inf rfl h, fun h => (sim hf).inf rfl h⟩

variable [Nominal 𝔸 X]

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W F)} {c d : Tree (thrSigF 𝔸 F S).R X} {p : Part 𝔸 W F}

/-- X4 for the observational preorder. The same named observers and stop predicate are used. -/
theorem showsLe_iff :
    ShowsLeS M sem Sp D (Tree.relabel f hf c) (Tree.relabel f hf d) p ↔
      ShowsLeS (M.restrict f) sem Sp D c d p := by
  constructor <;> intro h <;> constructor <;> intro E _ A q t T o hD hs ho hfit
  · intro δ r he
    have hh := h.ends E A q t T o hD hs ho
    rw [← pool_one hf, ← pool_one hf] at hh
    exact (ends_iff hf).mp (hh ((fits_iff hf).mpr hfit) _ _ ((ends_iff hf).mpr he))
  · simpa only [← pool_one hf, fits_iff, covers_iff] using
      (h.covers E A q t T o hD hs ho (by rw [← pool_one hf, fits_iff]; exact hfit))
  · simpa only [← pool_one hf, fits_iff, divAt_iff] using
      (h.divAt E A q t T o hD hs ho (by rw [← pool_one hf, fits_iff]; exact hfit))
  · simpa only [← pool_one hf, fits_iff, infs_iff] using
      (h.infs E A q t T o hD hs ho (by rw [← pool_one hf, fits_iff]; exact hfit))
  · rw [← pool_one hf, fits_iff] at hfit
    rw [← pool_one hf, ← pool_one hf]
    intro τ r he
    obtain ⟨δ, he', rfl⟩ := (ends_image hf).mp he
    exact (ends_iff hf).mpr (h.ends E A q t T o hD hs ho hfit δ r he')
  · rw [← pool_one hf, fits_iff] at hfit
    simpa only [← pool_one hf, covers_iff] using h.covers E A q t T o hD hs ho hfit
  · rw [← pool_one hf, fits_iff] at hfit
    simpa only [← pool_one hf, divAt_iff] using h.divAt E A q t T o hD hs ho hfit
  · rw [← pool_one hf, fits_iff] at hfit
    simpa only [← pool_one hf, infs_iff] using h.infs E A q t T o hD hs ho hfit

end SSA.SignatureRestriction.Proofs
