module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong4.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong3.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSeq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolForget.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong4.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A X Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 X]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

/-! ## The hypotheses of the congruence -/

/-- **The hypotheses of the congruence for loops**: the bodies `c` and `c'` are safe from each
part of the invariant `J`, for `J` again where they do not exit, and `c a ≤ c' a` at each part of
`J`. -/
structure LoopHypRev (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) : Prop where
  /-- (W1) -/
  hW : NomSepAlg.W1 𝔸 W
  /-- the actions keep what persists -/
  hM : ∀ a, M.PersAct a
  /-- the machine is equivariant -/
  hE : M.Equivariant
  /-- the machine invents no name -/
  hI : M.NoInvent
  /-- the formulas are equivariant -/
  hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ)
  /-- more names known keep the invariant -/
  hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂
  /-- the names of `c` -/
  hcs : FunSupports (↑sd : Set 𝔸) c
  /-- the names of `c'` -/
  hcs' : FunSupports (↑sd : Set 𝔸) c'
  /-- `c` is safe -/
  hc : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p
  /-- `c'` is safe -/
  hc' : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p
  /-- the bodies are in the order -/
  hle : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    LeRev M sem D (c a) (c' a) p

/-! ## A pool whose thread is about to start a round -/

/-- **A pool whose thread `t` is about to start a round.**  The first pool `σ₁` has `t` at the
result `a` on the right, with the part `r` in the invariant, and is good for `t` that only returns, in
the invariant; with the state `x` of the environment that goes on, it is the pool `σc` of the loop of `c`
beside `E` at `qc`, and the pool of `u'` of the loop of `c'`.  The names known are `D`. -/
structure BdryAtRev (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (t : 𝔸)
    (u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
    (x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (a : A) (r : Part 𝔸 W Fml)
    (σc : Cfg 𝔸 S W Fml Y) (qc : E.Q) (ρ' : Cfg 𝔸 S W Fml Y) : Prop where
  /-- the thread -/
  thr : σ₁.pool.val t = some (Tree.ret (Sum.inr a), r)
  /-- the first pool is good -/
  good : GoodQRev M sem (only t fun D => sumPost Set.univ (J D)) D σ₁ x.2.1
  /-- the names of the loop are known -/
  base : sd ⊆ D
  /-- the names of the first pool -/
  pool : Supports (↑D : Set 𝔸) σ₁
  /-- the names of the state of the environment that goes on -/
  state : Supports (↑D : Set 𝔸) x
  /-- the pool of the loop of `c` -/
  left : FRelRev M sem E (Tree.go c) (D, σc, qc) (D, σ₁, x)
  /-- its names are known -/
  known : Known E D σc qc
  /-- the pool of the loop of `c'` -/
  right : PRel (Cont (Tree.go c')) NoRes σ₁ ρ'
  /-- beside `E` -/
  join : JRel sem E u' (D, ρ', x)

end Pool

end SSA
