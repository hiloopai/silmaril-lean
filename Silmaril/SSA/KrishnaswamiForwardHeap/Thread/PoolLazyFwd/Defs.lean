module

public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwd.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwd.lean
   Revision 30ccd958f37d44b101d9d423e986ba6e81917c83. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V30ccd958.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg
open _root_.SSA.V0ec8184a.SC.Pool (FwdAt)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

/-- **The heaps of the two sides, from the invariants of the lazy side and the clauses `proph`,
`rest`, `tbl`, `restTbl`, `prodR` of `FwdAt`**, after the result of the round is taken (it is
proved in `PoolLazyFwdHeapInv.lean`: `fwdHeapInv`).  `σa` is the real pool of the round renamed
by `θ`, `ρa` the real rest renamed, `ga` the real product renamed, which is the product of the parts
of `ρa` with the part of the liberal environment.

It is the computation of `back_heap_eq` read the other way: with `π := bdPerm pre`, the real side is
`π • X · Y` and the lazy side `X · Y'` where `X` is the parts of the own table, of the threads of the
lazy rest and its rest slot, `Y` the common entries of the two tables with the part of the liberal
environment, and `Y'` is `Y` with parts `emp` at the entries that the own table overrides or that are
parked; `π` fixes what `X` owns (`noOwn`, `seenProd`, `Proph.seen`), and (V) gives the clause; a slot
of `A` is a common entry, or `env` with the two parts equal.  It is used at the state after a move, to
show that the lazy pool fits there.  The hypotheses on the model are fields of `BackHyp`: (V), and
two facts of `own` (kept by the permutations; within the support).  (V) is applied to the whole of
the lazy product renamed, and where the part of the environment is left out associativity is
enough. -/
def FwdHeapInv (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸) (F : E.Q → Prop) : Prop :=
  ValSwap own →
  (∀ (π : FinPerm 𝔸) (h : W), own (π • h) = (own h).map π.toEmbedding) →
  (∀ h : W, own h ⊆ supp h) →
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

end SSA.V30ccd958.SC.Pool
