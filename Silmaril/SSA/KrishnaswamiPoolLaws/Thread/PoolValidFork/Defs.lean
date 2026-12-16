module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidInv.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolFork.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong3.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidFork.lean
   Revision 0073283811a26494f0d9949b79fb87b73d97a6fe. See docs/ssa/ssa-v2/krishnaswami-pool-laws.md. -/

/-!
# The rule of `fork`, for a triple on runs (invariant-safety.md §4, (J3))

`fork[P, Qf]` followed by `κ` is valid on runs with the part `p` (`ValidRuns`, `PoolValid.lean`), if `P` is
precise and `p` has a part in `P`; the child is valid with each such part, for a thread that returns
nothing and stops with a part of `Qf`; and the parent is valid with the other part and the handle
of the child.  Both are asked knowing the id of the child, which is new.  No safety is asked.

Until the thread forks, the pool has this one thread, at `fork`, with the part `p` (`ForkPre`): only the
environment moves.  The step of `fork` leaves a pool of two threads with no result.  It has two
readings (`Both`, `PoolUnion.lean`): the parent beside `E` with the child, and the child beside `E` with the
parent.  Along the runs of the first, validity of the parent gives what is asked of the parent
(`ParentAt`), and along the runs of the second, validity of the child gives that the child has no
result (`ChildAt`).  A transition keeps the two readings (`Both.tr`), so each state that the pool reaches
has them, and what is asked of the parent is read off the first (`Both.okAt`): a result of the pool is
on the left in one of the two, so it is a result of the parent; and the parent is never a thread
of the pool beside (`beside_ids_reach`), so at `stop` it is on the left.

* `ForkPre`, `ForkPre.okAt`, `ForkPre.tr`: the pool until it forks; the step of `fork` gives the two readings.
* `ParentAt`, `ChildAt`, `Both.okAt`: what the two readings have, and what they give.
* `ValidRuns.fork`: **the rule.**  It uses (union) with what the two readings always have, and nothing
  else of the two sides.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml X}
  {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-! ## The two readings after the fork -/

/-- What the reading with the parent `t` on the left has along its runs: the state is in order, it
is as validity of the parent asks, and `t` is no thread of the pool beside. -/
def ParentAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    (Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (t : 𝔸)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)) : Prop :=
  Ok M sem (E.beside M sem fun _ => False) v ∧ OkAt M sem Post Sp t v.1 v.2.1 ∧
    t ∉ v.2.2.1.pool.dom

/-- What the reading with the child `a` on the left has along its runs: the state is in order, and
it is as validity of the child asks, for a thread that returns nothing and stops with a part of
`Qf`. -/
def ChildAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    (Qf : Fml) (a : 𝔸)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)) : Prop :=
  Ok M sem (E.beside M sem fun _ => False) v ∧
    OkAt M sem (fun _ => (∅ : Set (X × Part 𝔸 W Fml))) (fun _ => sem Qf) a v.1 v.2.1

/-! ## The pool until it forks -/

/-- A state of the pool of the one thread `t`, at `c` with the part `p` and the run token `o`, beside `E`:
the names known have `D₀` and the names of the state, the pool fits, and it has no result. -/
inductive ForkPre (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (D₀ : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (t : 𝔸)
    (p : Part 𝔸 W Fml) (o : Option Fml) : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  | mk {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
      {rest : Part 𝔸 W Fml} {q : E.Q} :
      D₀ ⊆ D → Known E D (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) q →
      Fits sem (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) (E.part q) →
      tk.val t = o → out.dom = ∅ →
      ForkPre sem E D₀ c t p o (D, ⟨T, FMap.single t (c, p), tk, out, rest⟩, q)

end Pool

end SSA
