module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBack.Defs
public import Silmaril.SSA.KrishnaswamiRenameRun.Thread.PoolRenameRun.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLiberalJoinOk.lean
   Revision 6807f84994b3fcea242231f64cc8f6ebc6d1246e. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V6807f849.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- The pool `σ` is `σ₁` and `σ₂`, each with its table. -/
structure Spl (σ σ₁ σ₂ : Cfg 𝔸 S W Fml X) : Prop where
  lk : Mix σ.lk σ₁.lk σ₂.lk
  th : Mix σ.th σ₁.th σ₂.th
  pool : Mix σ.pool σ₁.pool σ₂.pool
  tok : Mix σ.tok σ₁.tok σ₂.tok
  out : Mix σ.out σ₁.out σ₂.out
  rest : Join σ₁.rest σ₂.rest σ.rest

/-- The table `Tm` is `T₂` at the names of `P` and `T` elsewhere. -/
def TblMg (P : Finset 𝔸) (T₂ T Tm : Tbl 𝔸 W Fml) : Prop :=
  (∀ a, Tm.lk.val a = if a ∈ P then T₂.lk.val a else T.lk.val a) ∧
    (∀ a, Tm.th.val a = if a ∈ P then T₂.th.val a else T.th.val a)

/-- The pool `m` is the pool `ρ` and the pool `σ₂`, and its table is that of `σ₂` at the names of `P`
and that of `ρ` elsewhere. -/
structure MgRel (P : Finset 𝔸) (σ₂ ρ m : Cfg 𝔸 S W Fml X) : Prop where
  pool : Mix m.pool ρ.pool σ₂.pool
  tok : Mix m.tok ρ.tok σ₂.tok
  out : Mix m.out ρ.out σ₂.out
  rest : Join ρ.rest σ₂.rest m.rest
  tbl : TblMg P σ₂.toTbl ρ.toTbl m.toTbl

/-- **`LibJoin` with the clauses that the proof asks.**  Each added clause says which case asks it. -/
structure LibJoinX (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (π : FinPerm 𝔸)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m : Cfg 𝔸 S W Fml X) : Prop where
  base : LibJoin M sem E G π v u m
  /-- **Added (case (2); and (3)–(5) by the same reading).**  The clause `free`, with a support that
  is among the names known and has the names that `E` has for good.  `G ⊆ v.1` is asked by the
  renaming, which must fix `G` and move the names that a step makes off the names known of the
  target; `G ⊆ s` is asked to keep the clause along a step of `ρ`: a thread learns the names of the
  whole, which has the part of `E`, whose names are in `G` and those of the state of `E`.  On runs:
  at the first state no stand-in is made, and the stand-ins are new names; a step makes names that
  are new, and those it learns are of the whole. -/
  freeX : ∃ s : Finset 𝔸, s ⊆ v.1 ∧ G ⊆ s ∧ Supports (↑s : Set 𝔸) v.2.1 ∧
    Supports (↑s : Set 𝔸) v.2.2.pool ∧ Supports (↑s : Set 𝔸) v.2.2.env ∧ Disjoint s v.2.2.free
  /-- **Added (case (2)).**  No thread of `ρ` has the name of an entry that the threads of the liberal
  environment made.  Asked at `stopRest` (and `stop`): the entry of the thread in the table of the one
  pool is that of `ρ` only if its id is not of `priv`.  On runs: a thread of `ρ` has a name made by `ρ`,
  which is new, or one it had at the start, when `priv` is empty; a name of `priv` is made by a thread
  of the liberal environment, new or a stand-in, and a stand-in is no id of `ρ` (`freeX`). -/
  privIds : Disjoint v.2.2.priv (v.2.1.pool.dom ∪ v.2.1.out.dom)

end

end SSA.V6807f849.SC.Pool
