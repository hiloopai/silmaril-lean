module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkFork.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolInv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkFork.lean
   Revision da05da6f8d7475cbe0d10f7d96104f91d302e04c. See docs/ssa/ssa-v2/comparisons/krishnaswami-fork-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace LawRuns.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X}

/-- Relate the two fork orders before, between and after the forks of the first pool.
Initially the second pool must be sound beside this observer. -/
inductive FFRel (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (D₀ : Finset 𝔸) (t : 𝔸) (P₁ Q₁ P₂ Q₂ : Fml)
    (k₁ k₂ : Tree (thrSigF 𝔸 Fml S).R X) (r : 𝔸 → 𝔸 → Tree (thrSigF 𝔸 Fml S).R X) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- The first pool is known and the second is sound. -/
  | start {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} {p : Part 𝔸 W Fml} :
      D' ⊆ D → D₀ ⊆ D →
      Known E D (⟨T, FMap.single t
        (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b, p), tk, out, rest⟩ :
          Cfg 𝔸 S W Fml X) q →
      Sound M sem E (D', (⟨T, FMap.single t
        (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b, p), tk, out, rest⟩ :
          Cfg 𝔸 S W Fml X), q) →
      FFRel M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r 2
        (D, ⟨T, FMap.single t
          (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b, p), tk, out, rest⟩, q)
        (D', ⟨T, FMap.single t
          (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b, p), tk, out, rest⟩, q)
  /-- After renaming, the second pool has one additional child. -/
  | mid {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X}
      {q : E.Q} {a b' : 𝔸} {pp pp' pc ps : Part 𝔸 W Fml} :
      FreshRel E D₀ {b'} u (D, σ, q) → D' ⊆ D →
      FJThr b' t Q₂ (forkN P₂ Q₂ k₂ fun b => r a b) (r a b') k₂ pp pp' pc ps σ τ →
      pc ∈ sem P₂ → Fits sem τ (E.part q) →
      FFRel M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r 1 u (D', τ, q)
  /-- The two states are now related by renaming. -/
  | done {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : RenRel E D₀ u v →
      FFRel M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r 0 u v

end LawRuns.SC.Pool

end SSA
