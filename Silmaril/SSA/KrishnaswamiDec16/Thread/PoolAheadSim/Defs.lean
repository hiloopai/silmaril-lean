module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawDetach.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolThSet.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolAheadSim.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# A pool that is behind by a `join` or a `detach`, with other threads

A pool whose thread `t` is at `join a; c` or at `detach a; c`, and the pool in which it has done that node:
the table without `a`, and `t` at `c`.  The other threads take the same steps on the two tables: they
have no handle of `a` (`Step.carry_th`).

* `AhR`, `ahR_carries`: the two pools; the relation is kept as `Step.carry_th` asks.
* `AheadRel`, `ahead_isim`: **a pool that is behind by a `join` or a `detach`, with any other threads, is
  simulated by the pool ahead.**
* `Step.detachN_eq`, `Step.joinN_eq`: the step of the thread at `detach a; c`, and at `join a; c`.
* `ahead_isim_detach`, `ahead_isim_join`: the two cases.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X} {t a : 𝔸}

/-! ## The relation -/

/-- The pool `σ` has the thread `t` at `c₀`, which is `join a; c` or `detach a; c`, with the part `p`, and `τ` is
`σ` after that node: the table without `a`, and `t` at `c` with the part `p'`.  The entry of `a` in `σ` is one
that the node takes off, and `a` is not another thread of the pool. -/
def AhRD16 (sem : Fml → Set (Part 𝔸 W Fml)) (a t : 𝔸) (Q : Fml) (pq : Part 𝔸 W Fml)
    (c₀ c : Tree (thrSigF 𝔸 Fml S).R X) (p p' : Part 𝔸 W Fml) (σ τ : Cfg 𝔸 S W Fml X) : Prop :=
  σ.pool.val t = some (c₀, p) ∧ (a ∈ σ.pool.dom → a = t) ∧
    Behind sem a Q pq σ.toTbl ∧ τ = (σ.withTbl (σ.toTbl.thDel a)).setThr t c p'

/-- A pool whose thread `t` is at `c₀`, and the pool in which it has done that node; or the same
pool, when it has. -/
inductive AheadRelD16 (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t a : 𝔸) (Q : Fml)
    (pq : Part 𝔸 W Fml) (c₀ c : Tree (thrSigF 𝔸 Fml S).R X) (p p' : Part 𝔸 W Fml) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- the left has not done the node -/
  | mid {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} : D' ⊆ D → a ∈ D →
      AhRD16 sem a t Q pq c₀ c p p' σ τ → AheadRelD16 sem E t a Q pq c₀ c p p' 1 (D, σ, q) (D', τ, q)
  /-- it has -/
  | done {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : w.1 ⊆ u.1 → w.2 = u.2 →
      AheadRelD16 sem E t a Q pq c₀ c p p' 0 u w

end Pool

end SSA
