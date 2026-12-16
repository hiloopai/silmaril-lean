module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolSeq.Thms
import Silmaril.Proofs.SSA.KrishnaswamiGuarded.Thread.PoolLoopSpare

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLoopSpare.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- **A finite run of a pool whose threads go on with the loop is a run of the pool whose
threads go on with the loop cut off, with rounds to spare.**  The pool `σ₀` is the pool before the loop.
There are `n` and a pool `σ₀'` before the loop at the end of the run, such that for each `k`, every pool `τ`
whose threads go on with the loop cut off after `n + k` rounds or more, and then with any `d`, has the
run: to the same names and the same state of the environment, and to a pool that is `σ₀'` followed
by the loop cut off after `k` rounds or more. -/
theorem cut_reach_spare {E : Env 𝔸 W Fml Y} (d : A → Tree (thrSigF 𝔸 Fml S).R Y)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach u u') :
    ∀ σ₀ : Cfg 𝔸 S W Fml (Y ⊕ A), PRel (Bnd (Tree.dagger c)) InlRel σ₀ u.2.1 →
      ∃ (n : ℕ) (σ₀' : Cfg 𝔸 S W Fml (Y ⊕ A)), PRel (Bnd (Tree.dagger c)) InlRel σ₀' u'.2.1 ∧
        ∀ (k : ℕ) (τ : Cfg 𝔸 S W Fml Y), PRel (CutGE c d (n + k)) InlRel σ₀ τ →
          ∃ τ' : Cfg 𝔸 S W Fml Y,
            (sys M sem E).Reach (u.1, τ, u.2.2) (u'.1, τ', u'.2.2) ∧
            PRel (CutGE c d k) InlRel σ₀' τ' :=
  proof_cut_reach_spare d hr

end Pool

end SSA
