module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepHeap.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrLem.lean
   Revision 15c66f83a0031b17f41e3aecef9629df9981d07f. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V15c66f83.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}

/-- **The clause `heap` from the invariants of the lazy side and the clauses `proph`, `rest`, `tbl`,
`restTbl`** (a proposition: not proved).  `σa` is the real pool of the round renamed by `θ`, `ρa` the
real rest renamed, `ga` the real product renamed, which is the product of the parts of `ρa` with the
part of the liberal environment (a step of a thread of the rest gives it: the product of `BsThr`).

Why it is needed.  A step of a thread of the rest changes the part at the slot `env` on both sides
(the real product, the lazy product), and leaves the tables (or changes them only at entries that
are not common).  `heap` before does not give `heap` after: at an action of the model in an abstract
separation algebra the replacement of the part of the thread does not keep "whatever joins with the
real side joins with the lazy side"; and after a step that only drops a token of the real product
(a `detach` or a `join` of an entry of `priv`, whose handle the lazy side does not show) the real and
the lazy part at `env` may become equal, so a set `A` with `env` is allowed after and not before, and
`heap` with that `A` (the tables only) is not a consequence of `heap` before.  It holds of the states
of the relation by the computation of `back_heap_eq` read the other way: with `π := bdPerm pre`, the
real side is `π • X · Y` and the lazy side `X · Y'` where `X` is the parts of the own table, of the
threads of the lazy rest and its rest slot, `Y` the common entries of the two tables with the part
of the liberal environment, and `Y'` is `Y` with parts `emp` at the entries that the own table
overrides or that are parked; `π` fixes what `X` owns (`noOwn`, `seenProd`, `Proph.seen`), and (V)
gives the clause; a slot of `A` is a common entry, or `env` with the two parts equal. -/
def FwdHeapInv (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸) (F : E.Q → Prop) : Prop :=
  ValSwap own → (∀ h : W, own h ⊆ supp h) → (∀ a b c : W, Join a b c → own a ⊆ own c) →
  ∀ (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸) (D : Finset 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (σa : Cfg 𝔸 S W Fml Zr)
    (σl : Cfg 𝔸 S W Fml Z) (ρa : Cfg 𝔸 S W Fml Y) (ga : Part 𝔸 W Fml),
    Proph pre x → BackPool (bdPerm pre) σl x ρa →
    BackTbl (bdPerm pre) ∅ σl x (ρa.withTbl σa.toTbl) → ρa.toTbl = Tbl.nil →
    BackInv (Q := E.Q) sem own G gh D σl (LzSt.noFree x) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)
      (E.part x.env.env) →
    BigJoin (ρa.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) ρa.slots ga →
    HeapRel σa ga σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x)

end

end SSA.V15c66f83.SC.Pool
