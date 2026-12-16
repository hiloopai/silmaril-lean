module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolResume.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolWeak.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolReplace.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolResume.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}

variable {Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

/-- A state of the pool that goes on with `d`, beside `E`, and a state of the pool `σ₁` beside the
environment that goes on.  The pool `ρ₁` is `σ₁` followed by `d`, and the pool beside `E` is `ρ₁` and the pool of
the environment, side by side.  The second state knows the names of the first, and at most the
names of the whole besides; the threads of `σ₁` are known.  The first state has the invariant `I`. -/
def FRelOf (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    (I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop)
    (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)) : Prop :=
  ∃ ρ₁ : Cfg 𝔸 S W Fml Y, PRel (Cont d) NoRes v.2.1 ρ₁ ∧
    JRel sem E (v.1, u.2.1, u.2.2) (v.1, ρ₁, v.2.2) ∧ u.1 ⊆ v.1 ∧
    (∀ z, FitsAt sem u.2.1 (E.part u.2.2) z → v.1 ⊆ u.1 ∪ supp z.1) ∧
    I u ∧ v.2.1.pool.dom ∪ v.2.1.out.dom ⊆ v.1

/-- `FRelOf`, for a first state that is good: each thread of the pool beside `E` is safe. -/
def FRelGood (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)) : Prop :=
  FRelOf sem E (fun u => GoodRev M sem u.1 u.2.1 (E.part u.2.2)) d u v

end Pool

end SSA
