module

public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnifSwap.lean
   Revision 289d585a765bc1737371ed5ef57352dee26cf747. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.SC.Pool.Proofs

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} {J₀ : Set (A × Part 𝔸 W Fml)}

theorem EquivRet.round_swap (hτs : FunSupports (↑sd : Set 𝔸) τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      EquivRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D) (π : FinPerm 𝔸)
    (hπ : ∀ b ∈ sd ∪ supp (τ a) ∪ supp p, π b = b)
    (hπa : Supports (↑D : Set 𝔸) (Tree.ret (π • a) : Tree (thrSigF 𝔸 Fml S).R A)) :
    EquivRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (Tree.bind (c (π • a)) (Tree.rmap τ)) p := by
  have hπsd : ∀ b ∈ sd, π b = b := fun b hb =>
    hπ b (Finset.mem_union_left _ (Finset.mem_union_left _ hb))
  have hτ : τ (π • a) = τ a := by
    rw [← hτs π (fun b hb => hπsd b (Finset.mem_coe.1 hb)) a]
    exact smul_eq_of_fixes_supp fun b hb =>
      hπ b (Finset.mem_union_left _ (Finset.mem_union_right _ hb))
  have hp : π • p = p := smul_eq_of_fixes_supp fun b hb => hπ b (Finset.mem_union_right _ hb)
  have hm' : (π • a, p) ∈ Machine.namesPost J₀ D := by
    refine ⟨?_, hm.2⟩
    have := hJ₀ π hπsd a p hm.1
    rwa [hp] at this
  have h1 := hle D a p hsd ha hm
  have h2 := hle D (π • a) p hsd hπa hm'
  rw [hτ] at h2
  exact h1.trans h2.symm

end SSA.SC.Pool.Proofs
