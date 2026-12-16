module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong3.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong3.lean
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

/-- The pool `σ` is good for a thread `t` that only returns, in `Q`, and its outbox has only results
of `t`, in `Q`. -/
structure KeptRev (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (t : 𝔸)
    (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X)
    (g : Part 𝔸 W Fml) : Prop where
  /-- the pool is good -/
  good : GoodQRev M sem (only t Q) D σ g
  /-- the outbox -/
  out : ∀ s x p, σ.out.val s = some (x, p) → s = t ∧ (x, p) ∈ Q D

namespace KeptRev

variable {t : 𝔸} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}

theorem mono (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (h : KeptRev M sem t Q D σ g) (hD : D ⊆ D') :
    KeptRev M sem t Q D' σ g :=
  ⟨h.good.mono (only_mono hQ) hD, fun s x p ho => ⟨(h.out s x p ho).1, hQ D D' hD (h.out s x p ho).2⟩⟩

end KeptRev

end Pool

end SSA
