module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidInv.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolResumeStep.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolUnion.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolBridge.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolLoopCong6.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidSeq.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X X' Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## The two readings of the pool that goes on -/

variable [Nominal 𝔸 Y] [Nominal 𝔸 Z]

section Seq

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Post : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸} {o : Option Fml} {D₀ : Finset 𝔸}

/-- **The two readings of a state of the pool that goes on with `d`**, beside `E`.  In both the pool `ρ₁` is
`σ₁` followed by `d`, the pool `σ` is `ρ₁` beside `E` with `σ₂`, no thread of `σ₁` is at `ret`, and the pool `σ₁` beside the
environment that goes on is valid for `Mid`, with the same names known.

* `first`: no thread has gone on, and the thread `t`, while it is in the pool, has the run token `o`.
* `second`: the thread `t` has gone on.  The pool `σ` is also `τ₁` beside `E` with `τ₂`, valid for `Post`; no id is
  on the right in both readings; and `t` is no thread of `σ₁`. -/
inductive SeqInv (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (d : Z → Tree (thrSigF 𝔸 Fml S).R Y)
    (Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)) (Post : Finset 𝔸 → Set (Y × Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (t : 𝔸) (o : Option Fml) (D₀ : Finset 𝔸) :
    Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop
  | first {D : Finset 𝔸} {σ ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {σ₁ : Cfg 𝔸 S W Fml Z}
      {g₁ : Part 𝔸 W Fml} {q : E.Q} :
      D₀ ⊆ D → Known E D σ q → PRel (Cont d) NoRes σ₁ ρ₁ →
      JRel sem E (D, σ, q) (D, ρ₁, (σ₂, g₁, q)) →
      Valid M sem (E.resume M sem d fun _ => False) Mid Sp t (D, σ₁, (σ₂, g₁, q)) →
      (∀ s y p, σ₁.pool.val s ≠ some (Tree.ret y, p)) →
      σ₂.pool.dom ∪ σ₂.out.dom = ∅ → (t ∈ σ.pool.dom → σ.tok.val t = o) → t ∈ D →
      SeqInv M sem E d Mid Post Sp t o D₀ (D, σ, q)
  | second {D : Finset 𝔸} {σ ρ₁ σ₂ τ₁ τ₂ : Cfg 𝔸 S W Fml Y} {σ₁ : Cfg 𝔸 S W Fml Z}
      {g₁ g₂ : Part 𝔸 W Fml} {q : E.Q} :
      Known E D σ q → PRel (Cont d) NoRes σ₁ ρ₁ →
      JRel sem E (D, σ, q) (D, ρ₁, (σ₂, g₁, q)) →
      Valid M sem (E.resume M sem d fun _ => False) Mid Sp t (D, σ₁, (σ₂, g₁, q)) →
      (∀ s y p, σ₁.pool.val s ≠ some (Tree.ret y, p)) →
      JRel sem E (D, σ, q) (D, τ₁, (τ₂, g₂, q)) →
      Valid M sem (E.beside M sem fun _ => False) Post Sp t (D, τ₁, (τ₂, g₂, q)) →
      Disjoint (σ₂.pool.dom ∪ σ₂.out.dom) (τ₂.pool.dom ∪ τ₂.out.dom) →
      t ∉ σ₁.pool.dom → t ∈ D → SeqInv M sem E d Mid Post Sp t o D₀ (D, σ, q)

end Seq

end Pool

end SSA
