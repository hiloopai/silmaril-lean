module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawDetach.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolThSet.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawDetachFork.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See NOTICES/KrishnaswamiSSA. -/

/-!
# `detach-past`, for `fork` (equations.md 4.12; theorems.md (L2))

`detach a; fork[P, Q] c r ≃ fork[P, Q] c (b. detach a; r b)`, at each part with which both are safe.

From left to right the pools have one thread until the left forks: the left detaches `a` and is
ahead by the `detach`; when it forks, the right forks the same child and its parent detaches `a`.

From right to left, when the left forks the right detaches `a` and forks the same child.  Then
the pools have two threads, and more as the child forks, and the right is ahead by the `detach`
of `a` until the parent of the left detaches `a`.  The other threads take the same steps on the two
tables: they have no handle of `a` (`Step.carry_th`).

* `detachK a κ`: the continuation `κ` of a `fork`, with `detach a` before the parent.
* `daf_mid`, `LeS.detach_fork`: **what `detach a; fork c r` shows, `fork c (b. detach a; r b)` shows.**
* `AhR`, `ahR_carries`: a pool whose thread `t` is at `detach a`, and the pool in which it has detached
  `a`; the relation is kept as `Step.carry_th` asks.
* `AheadRel`, `ahead_isim`: **a pool that is behind by a `detach`, with any other threads, is simulated
  by the pool ahead.**
* `DFRel`, `dfb_isim`, `LeS.fork_detach`: **what `fork c (b. detach a; r b)` shows, `detach a; fork c r` shows.**
* `EquivS.detach_fork`: **`detach-past`, for `fork`.**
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

/-- The continuation of a `fork`, with `detach a` before the parent. -/
noncomputable abbrev detachK (a : 𝔸) {P Qf : Fml}
    (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X) :
    (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X :=
  Sum.elim (fun b => detachN a (κ (Sum.inl b))) fun u => κ (Sum.inr u)

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X} {t a : 𝔸} {P Qf : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

/-! ## A pool that is behind by a `detach`, with other threads -/

/-- The pool `σ` has the thread `t` at `detach a; c` with the part `p`, and `τ` is `σ` after that `detach`: the
table without `a`, and `t` at `c` with the part `p₀`.  The entry of `a` in `σ` is one that a `detach` takes
off, and `a` is not another thread of the pool. -/
def AhR (sem : Fml → Set (Part 𝔸 W Fml)) (a t : 𝔸) (Q : Fml)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p p₀ : Part 𝔸 W Fml) (σ τ : Cfg 𝔸 S W Fml X) : Prop :=
  σ.pool.val t = some (detachN a c, p) ∧ (a ∈ σ.pool.dom → a = t) ∧
    Behind sem a Q emp σ.toTbl ∧ τ = (σ.withTbl (σ.toTbl.thDel a)).setThr t c p₀

/-- A pool whose thread `t` is at `detach a; c`, and the pool in which it has detached `a`; or the same
pool, when it has. -/
inductive AheadRel (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t a : 𝔸) (Q : Fml)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p p₀ : Part 𝔸 W Fml) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- the left has not detached `a` -/
  | mid {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} : D' ⊆ D → a ∈ D →
      AhR sem a t Q c p p₀ σ τ → AheadRel sem E t a Q c p p₀ 1 (D, σ, q) (D', τ, q)
  /-- it has -/
  | done {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : w.1 ⊆ u.1 → w.2 = u.2 →
      AheadRel sem E t a Q c p p₀ 0 u w

/-! ## From right to left -/

/-- The pool of `fork c (b. detach a; r b)` and the pool of `detach a; fork c r`, along a run of the first:
before the `fork`, and after it, when the second is ahead by the `detach`. -/
inductive DFRel (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t a : 𝔸) {P Qf : Fml}
    (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (Q : Fml) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- before the `fork` -/
  | start {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} : D' ⊆ D → a ∈ D →
      DFRel sem E t a κ p Q 2
        (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ), p), tk, out,
          rest⟩, q)
        (D', ⟨T, FMap.single t (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ), p), tk, out,
          rest⟩, q)
  /-- after it -/
  | ahead {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {c : Tree (thrSigF 𝔸 Fml S).R X}
      {p₁ p₁' : Part 𝔸 W Fml} : Join p₁' (hdl W a Q) p₁ →
      AheadRel sem E t a Q c p₁ p₁' n u w → DFRel sem E t a κ p Q n u w

end Pool

end SSA
