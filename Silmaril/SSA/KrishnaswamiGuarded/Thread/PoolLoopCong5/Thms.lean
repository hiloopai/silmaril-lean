module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong5.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolLoopCong4.Thms
import Silmaril.Proofs.SSA.KrishnaswamiGuarded.Thread.PoolLoopCong5

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLoopCong5.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' C Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 C] [Nominal 𝔸 Y] {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml Y}
  [MulAction (FinPerm 𝔸) E.Q]
  {JL : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {JR : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {K₀ : Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {lam : A → C} {rho : A' → C} {t : 𝔸}

/-- **A stage, for the infinite traces.**  Where the thread is about to start a round and the pool
with the loop of `c` for it has an infinite run, the pool has one, or it has a run with a marked move
to a pool where the thread is about to start a round again, and which with the loop of `c` for it has
an infinite run. -/
theorem bdry_inf_stage_via_sound (H : LoopHypFin M sem JL JR K₀ sd c c' lam rho) {D_R D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {a : A} {b : A'} {p : Part 𝔸 W Fml}
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hi : (sys M sem E).Inf (D, σ.setThr t (Tree.dagger c a) p, q)) :
    (sys M sem E).Inf (D_R, σ, q) ∨
      ∃ (s₁ s₂ s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (a₂ : A) (b₂ : A')
        (p₂ : Part 𝔸 W Fml),
        (sys M sem E).Reach (D_R, σ, q) s₁ ∧ (sys M sem E).move s₁ true s₂ ∧
          (sys M sem E).Reach s₂ s₃ ∧
          BdrySound M sem E JL JR sd c' lam rho t s₃.1 D₂ s₃.2.1 s₃.2.2 a₂ b₂ p₂ ∧
          (sys M sem E).Inf (D₂, s₃.2.1.setThr t (Tree.dagger c a₂) p₂, s₃.2.2) :=
  proof_bdry_inf_stage_via_sound H hB hi

/-- **Two loops with related states: the infinite traces.**  With the hypotheses, if the pool of the
one thread `c† a`, at a part of both invariants, has a run with infinitely many marked moves beside an
environment with names, so has the pool of `c'† b`, for `b` related to `a`. -/
theorem infs_loop_via_sound (H : LoopHypFin M sem JL JR K₀ sd c c' lam rho) {D : Finset 𝔸} {a : A} {b : A'}
    {p : Part 𝔸 W Fml} {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A'))
    (heq : lam a = rho b) (hmL : (a, p) ∈ JL D) (hmR : (b, p) ∈ JR D)
    (hK : Start E D T t p o q) (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hi : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' b) p o) q :=
  proof_infs_loop_via_sound H hsd ha hb heq hmL hmR hK hF hi

end Pool

end SSA
