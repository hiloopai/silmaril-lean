module

public import Silmaril.Proofs.SSA.PoolBisim.Match
public import Silmaril.Proofs.SSA.PoolBisim.Finite
public import Silmaril.Proofs.SSA.PoolBisim.FinInput

/-!
# Closure under substitution and normalization to genuine pool runs

New proof for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7 and G4.
-/

@[expose] public section

universe u

namespace SSA.PoolBisim.Proofs
open Nom SepAlg Pool
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {K : Finset 𝔸}

variable {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {n : Nat} {Z : Cfg 𝔸 S W Fml X → E.Q → Prop}

private theorem Wins.of_reach {x y : Pos S E} (hr : (game M sem E F K).Reach x y)
    (hw : Wins M sem E F K y) : Wins M sem E F K x := by
  rcases hw with hi | ⟨w, hr', hf, hd⟩
  · exact Or.inl (Sys.Inf.of_reach hr hi)
  · exact Or.inr ⟨w, hr.trans hr', hf, hd⟩

/-- A witness with a given budget transfers across one substitution. -/
theorem possible_closed (law : Laws M sem E F K) (σ τ : Cfg 𝔸 S W Fml X) (q : E.Q) (n : Nat)
    (hk : ∃ D, Known E D σ q) (hf : Fits sem σ (E.part q)) (hs : Swap M sem σ τ)
    (hp : Possible M sem E F K (τ, q, n)) : Possible M sem E F K (σ, q, n) := by
  obtain ⟨G, hg, hwin⟩ := hp
  obtain ⟨H, hh, t, p, c, d, s, j⟩ := pairing_start (law.mono hg) hk hf hs n
  refine ⟨H, hg.trans hh, ?_⟩
  rcases rwins_cases (t := t) (hwin.rigid (law.mono hg) hh) with
    hi | ⟨z, hr, hz, hd⟩ | ⟨z, w, hr, he, ht, hw⟩
  · exact (j.infs hi).wins j.law j.dst.1.1
  · exact (j.div hr hz hd).wins j.law j.dst.1.1
  · obtain ⟨hr', hk'⟩ := j.cross hr he ht
    exact Wins.of_reach hr' (hw.wins j.law hk')

private theorem finish_closed (law : Laws M sem E (fun _ => False) K)
    (hZ : ∀ π : FinPerm 𝔸, (∀ a ∈ K, π a = a) → ∀ σ q, Z σ q → Z (π • σ) (π • q))
    (hcover : ∀ σ τ q, σ.pool.dom ≠ ∅ → Z σ q → Z τ q)
    (σ τ : Cfg 𝔸 S W Fml X) (q : E.Q) (n : Nat)
    (hk : ∃ D, Known E D σ q) (hf : Fits sem σ (E.part q)) (hs : Swap M sem σ τ)
    (hp : Finish M sem E K Z (τ, q, n)) : Finish M sem E K Z (σ, q, n) := by
  obtain ⟨G, hg, start⟩ := hp.rigid law hZ
  obtain ⟨H, hh, t, p, c, d, s, j⟩ := pairing_start (law.mono hg) hk hf hs n
  obtain ⟨z, hr, hz⟩ := start H hh
  rcases reach_cases (t := t) hr with hr | ⟨v, w, hv, he, ht, hw⟩
  · obtain ⟨hne, w, hw, eq⟩ := j.cover hr
    refine ⟨H, w.2, hg.trans hh, project_rigid j.law j.dst.1.1 (small_reach hw), ?_⟩
    rw [eq]
    exact hcover _ _ _ hne hz
  · obtain ⟨hv', hk'⟩ := j.cross hv he ht
    exact ⟨H, z.2, hg.trans hh, hv'.trans (project_rigid j.law hk' hw), hz⟩

theorem poolLe_swap (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E K σ q) (hK' : Known E K τ q)
    (hfit : Fits sem τ (E.part q)) (hG : Good M sem K σ (E.part q) ∨ LocalEnabled M)
    (hs : Swap M sem τ σ) : PoolLe M sem E K σ τ q := by
  obtain ⟨hd, hi⟩ := transfer_inf hW hM hE hI hsem hK hK' hG (by
    rintro E' _ F r law hpart _ hτ ⟨n, hp⟩
    have hf : Fits sem τ (E'.part r) := by rw [hpart]; exact hfit
    exact (possible_closed law τ σ r n ⟨K, hτ⟩ hf hs hp).extract law (possible_closed law) K)
  obtain ⟨he, hc⟩ := transfer_fin hW hM hE hI hsem hK hK' hG (by
    rintro E' _ Z r law hno hz hcover hpart _ hτ ⟨n, hp⟩
    have hf : Fits sem τ (E'.part r) := by rw [hpart]; exact hfit
    have closed := finish_closed law hz hcover
    exact (closed τ σ r n ⟨K, hτ⟩ hf hs hp).extract law hz hno closed K)
  exact ⟨he, hc, hd, hi⟩

end SSA.PoolBisim.Proofs
