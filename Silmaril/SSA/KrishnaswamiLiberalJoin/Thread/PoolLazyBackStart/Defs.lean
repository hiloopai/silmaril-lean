module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackOk.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackStart.lean
   Revision 6807f84994b3fcea242231f64cc8f6ebc6d1246e. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V6807f849.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

/-- **The invariants of a state of the liberal environment alone**, as the next stage needs them of
the state of the target: its product is that of the parts of its threads with the part of `E`; its
table has only entries that its threads made, and no thread of it that runs has a result; no name had
for good is a stand-in that is not made; some support of its pool and of the state of `E` has no
stand-in that is not made. -/
structure LibOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (x : LibSt 𝔸 S W Fml Y E.Q) : Prop where
  /-- the product -/
  prod : BigJoin (x.pool.part (E.part x.env)) x.pool.slots x.prod
  /-- the table has only entries that the threads made; no thread that runs has a result -/
  old : x.pool.lk.dom ∪ x.pool.th.dom ⊆ x.priv ∧ Disjoint x.pool.pool.dom x.pool.out.dom
  /-- no name had for good is a stand-in that is not made -/
  gFree : Disjoint G x.free
  /-- some support of the pool and of the state of `E` has no stand-in that is not made -/
  conf : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) x.pool ∧ Supports (↑s : Set 𝔸) x.env ∧
    Disjoint s x.free

end

end SSA.V6807f849.SC.Pool
