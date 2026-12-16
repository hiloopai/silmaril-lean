module

public import Silmaril.SSA.Krishnaswami.Thread.PoolFrameRun.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolUnframe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolFrameRun.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-- A state of a pool beside `E`, and the state beside `E` with `f`: `f` is in the part of the thread
`t`, which is safe without it, or in the part of the result of `t`, or the environment has taken
that result. -/
inductive FrRelRev (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    (t : 𝔸) (f : Part 𝔸 W Fml) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q →
      Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml)) → Prop
  | thr {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {c : Tree (thrSigF 𝔸 Fml S).R X}
      {p pf gf : Part 𝔸 W Fml} :
      σ.pool.val t = some (c, p) → Join p f pf → Join (E.part q) f gf → SafeRetRev M sem D c p →
      FrRelRev M sem E t f (D, σ.setThr t c pf, q) (D, σ, (q, some gf))
  | out {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {x : X} {p pf gf : Part 𝔸 W Fml} :
      σ.out.val t = some (x, p) → Join p f pf → Join (E.part q) f gf →
      FrRelRev M sem E t f (D, σ.putOut t x pf, q) (D, σ, (q, some gf))
  | done {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} :
      FrRelRev M sem E t f (D, σ, q) (D, σ, (q, none))

end Pool

end SSA
