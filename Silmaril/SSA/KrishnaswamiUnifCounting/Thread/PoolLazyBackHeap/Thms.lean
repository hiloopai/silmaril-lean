module

public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackLem.Thms
import Silmaril.Proofs.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackHeap

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackHeap.lean
   Revision 710257e12e8dac0ef061768bb347ce4983dafd56. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V710257e1.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

/-- **The heap equation.**  `cc` is the product of the parts of the pool of the source without the part of
the lazy environment, and `z'` the whole of the target: the pool of the rest beside the liberal
environment.  The state of the model of `z'` is that of `cc` joined with that of the lazy side, renamed
by the bindings to come.  The pool of the source has no result. -/
theorem back_heap_eq {gh : BkGh 𝔸} {D U : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {pre : List (𝔸 × 𝔸)}
    (hP : Proph pre x) (hPool : BackPool (bdPerm pre) σ x σ')
    (hTbl : BackTbl (bdPerm pre) gh.Pc σ x σ')
    (hLib : BackLib fz U gh.Pc D σ x.env (E.part x.env.env) x')
    (hInv : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)
      (E.part x.env.env))
    (hout : σ.out = FMap.empty) {g₀ cc z' : Part 𝔸 W Fml}
    (hcc : BigJoin (σ.part g₀) (σ.slots.erase .env) cc)
    (hz' : BigJoin (σ'.part ((SSA.SC.Pool.Env.liberal M sem E F).part x')) σ'.slots z') :
    Join cc.1 (bdPerm pre • x.prod.1) z'.1 :=
  proof_back_heap_eq hP hPool hTbl hLib hInv hout hcc hz'

end

end SSA.V710257e1.SC.Pool
