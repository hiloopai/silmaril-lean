module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeFin.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeTrunc.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolReplace.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeFin.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

open Pool in
theorem TEqRev.proof_showsFin (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQ : Monotone Q) (hSp : Monotone Sp) (h : M.TEqRev sem Q Sp D₀ c c' p) :
    ShowsFinS M sem Sp D₀ c c' p := by
  have key : ∀ (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q)
      (t : 𝔸) (T : Tbl 𝔸 W Fml) (o : Option Fml), D₀ ⊆ D → Start E D T t p o q → StopOk sem Sp o →
      Fits sem (Cfg.one T t c p o) (E.part q) → ∀ (D₂ : Finset 𝔸) (σ₂ : Cfg 𝔸 S W Fml X) (q₂ : E.Q),
      (sys M sem E).Reach (D, Cfg.one T t c p o, q) (D₂, σ₂, q₂) →
      Covers M sem E D (Cfg.one T t c' p o) q q₂ ∧
        (σ₂.pool.dom = ∅ → Ends M sem E D (Cfg.one T t c' p o) q σ₂ q₂) := by
    intro E _ D q t T o hD hS hSp' hfit D₂ σ₂ q₂ hr
    obtain ⟨n, hn⟩ := reach_trunc hr
    obtain ⟨τ₂, hr₂, hR₂⟩ := hn 0 (Cfg.one T t (Tree.trunc n c) p o)
      (prel_one_of T t ⟨n, by omega, rfl⟩ p o)
    have hle := h.le_trunc hW hM hE hI hsem n hQ hSp
    have hfit' : Fits sem (Cfg.one T t (Tree.trunc n c) p o) (E.part q) := by
      obtain ⟨z, hz⟩ := hfit
      exact ⟨z, fitsAt_one_iff.1 hz⟩
    have hcut : PRel IsCut Eq (Cfg.one T t (Tree.trunc n c') p o) (Cfg.one T t c' p o) :=
      prel_one_of T t ⟨n, rfl⟩ p o
    refine ⟨?_, fun hemp => ?_⟩
    · obtain ⟨D₃, τ₃, hr₃⟩ := hle.shows.covers E D q t T o hD hS hSp' hfit' q₂ ⟨D₂, τ₂, hr₂⟩
      obtain ⟨σ₃, hr', -⟩ := reach_of_trunc hr₃ hcut
      exact ⟨D₃, σ₃, hr'⟩
    · obtain rfl : τ₂ = σ₂ := hR₂.eq_of_dom_empty hemp
      obtain ⟨-, D₃, hr₃⟩ := hle.shows.ends E D q t T o hD hS hSp' hfit' τ₂ q₂ ⟨hemp, D₂, hr₂⟩
      obtain ⟨σ₃, hr', hR₃⟩ := reach_of_trunc hr₃ hcut
      obtain rfl : σ₃ = τ₂ := hR₃.eq_of_dom_empty hemp
      exact ⟨hemp, D₃, hr'⟩
  refine ⟨fun E _ D q t T o hD hS hSp' hfit σ₂ q₂ ⟨hemp, D₂, hr⟩ =>
      (key E D q t T o hD hS hSp' hfit D₂ σ₂ q₂ hr).2 hemp,
    fun E _ D q t T o hD hS hSp' hfit q₂ ⟨D₂, σ₂, hr⟩ =>
      (key E D q t T o hD hS hSp' hfit D₂ σ₂ q₂ hr).1⟩

open Pool in
theorem TEqRev.proof_equivS_of_inf (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQ : Monotone Q) (hSp : Monotone Sp) (h : M.TEqRev sem Q Sp D₀ c c' p)
    (hinf : ShowsInfS M sem Sp D₀ c c' p) (hinf' : ShowsInfS M sem Sp D₀ c' c p) :
    EquivSRev M sem Sp D₀ c c' p := by
  have hs : M.SafeDRev sem (fun _ => Set.univ) Sp D₀ c p :=
    h.unfold.safe.conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  have hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D₀ c' p :=
    h.unfold.safe'.conseq (fun _ _ _ => trivial) fun _ => subset_rfl
  exact ⟨⟨hs, hs', (h.proof_showsFin hW hM hE hI hsem hQ hSp).shows hinf⟩,
    ⟨hs', hs, (h.symm.proof_showsFin hW hM hE hI hsem hQ hSp).shows hinf'⟩⟩

open Pool in
theorem TEqRev.proof_equivS_of_depth (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQ : Monotone Q) (hSp : Monotone Sp) {k : ℕ} (hc : Tree.trunc k c = c)
    (hc' : Tree.trunc k c' = c') (h : M.TEqRev sem Q Sp D₀ c c' p) : EquivSRev M sem Sp D₀ c c' p := by
  have h1 := h.le_trunc hW hM hE hI hsem k hQ hSp
  have h2 := h.symm.le_trunc hW hM hE hI hsem k hQ hSp
  rw [hc, hc'] at h1
  rw [hc, hc'] at h2
  exact ⟨h1, h2⟩

end Machine

end SSA
