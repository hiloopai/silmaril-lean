module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong5.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong4.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolLoopCong5

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong5.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 Y] {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {t : 𝔸}

/-- **A stage, for the infinite traces.**  Where the thread is about to start a round and the pool of
the loop of `c` has an infinite run, the pool of the loop of `c'` has one, or it has a run with a marked
move to a pool where the thread is about to start a round again, and the pool of the loop of `c` has
an infinite run. -/
theorem bdry_inf_stageRev (H : LoopHypRev M sem J sd c c')
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)}
    {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {a : A} {r : Part 𝔸 W Fml}
    {σc : Cfg 𝔸 S W Fml Y} {qc : E.Q} {ρ' : Cfg 𝔸 S W Fml Y}
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ')
    (hi : (sys M sem E).Inf (D, σc, qc)) :
    (sys M sem E).Inf u' ∨
      ∃ (s₁ s₂ s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸)
        (σ₁₂ : Cfg 𝔸 S W Fml (Y ⊕ A)) (x₂ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (a₂ : A)
        (r₂ : Part 𝔸 W Fml) (σc₂ : Cfg 𝔸 S W Fml Y) (qc₂ : E.Q) (ρ'₂ : Cfg 𝔸 S W Fml Y),
        (sys M sem E).Reach u' s₁ ∧ (sys M sem E).move s₁ true s₂ ∧
          (sys M sem E).Reach s₂ s₃ ∧
          BdryAtRev M sem E J sd c c' t s₃ D₂ σ₁₂ x₂ a₂ r₂ σc₂ qc₂ ρ'₂ ∧
          (sys M sem E).Inf (D₂, σc₂, qc₂) :=
  proof_bdry_inf_stageRev H hB hi

/-- **(P4), loops, the infinite traces.**  With the hypotheses of the congruence, if the pool of the
one thread `c† a`, at a part of the invariant, has a run with infinitely many marked moves beside an
environment with names, so has the pool of `c'† a`. -/
theorem infs_daggerRev (H : LoopHypRev M sem J sd c c') {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml}
    {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D)
    (hK : Start E D T t p o q) (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hi : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' a) p o) q :=
  proof_infs_daggerRev H hsd ha hm hK hF hi

end Pool

end SSA
