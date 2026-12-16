module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolFreshSim.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawForkFork.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The laws of threads for pools: `fork-fork` (equations.md 4.12; theorems.md (L2))

`fork[P₁, Q₁] k₁ (a. fork[P₂, Q₂] k₂ (b. r a b)) ≃ fork[P₂, Q₂] k₂ (b. fork[P₁, Q₁] k₁ (a. r a b))`, at each part with
which both are safe.

The first pool forks `a`, and later `b`.  When it forks `a`, the second pool forks its two children:
the other one first, with a name `b'` that the first pool has not, and then `a`.  From there the
second pool has one thread more, which waits (`FJThr`), and the run of the first pool is renamed as
it goes so that it never has `b'` (`fresh_sim`).  When the first pool forks its second child, with
a name `b`, the two pools are the same up to the exchange of `b` and `b'` (`FJThr.fork_swap`), and
stay so (`ren_sim`).  The two splits of the part are the same, by precision of `P₁` and of `P₂`
(`ff_split`).

* `forkN P Q k r`: the tree of a `fork` with the child `k`.
* `ff_split`: the parts of the two orders.
* `FJThr.start2`: the pools after the first `fork` of one and the two of the other.
* `FJThr.fork_swap`: the pools after the second `fork`, up to the exchange of the names.
* `FFRel`, `ff_isim`, `FFRel.same`: the relation, which the steps and the moves keep.
* `LeS.fork_fork`, `EquivS.fork_fork`: **`fork-fork`**.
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
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

/-- The tree of a `fork` with the child `k`, and `r a` for the parent. -/
noncomputable abbrev forkN (P Q : Fml) (k : Tree (thrSigF 𝔸 Fml S).R X)
    (r : 𝔸 → Tree (thrSigF 𝔸 Fml S).R X) : Tree (thrSigF 𝔸 Fml S).R X :=
  Tree.node ⟨.inr .fork, (P, Q)⟩ (Sum.elim r fun _ => k)

section FF

variable [MulAction (FinPerm 𝔸) E.Q] {D₀ : Finset 𝔸} {t : 𝔸} {P₁ Q₁ P₂ Q₂ : Fml}
  {k₁ k₂ : Tree (thrSigF 𝔸 Fml S).R X} {r : 𝔸 → 𝔸 → Tree (thrSigF 𝔸 Fml S).R X}

/-- The pool that forks `a` then `b`, and the pool that forks `b` then `a`, along a run of the first:
before the first `fork`; between the two, when the second pool has forked both, with a name `b'`
that the first pool, renamed, has not; and after the second, when the pools are the same up to a
renaming. -/
inductive FFRel (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (D₀ : Finset 𝔸) (t : 𝔸) (P₁ Q₁ P₂ Q₂ : Fml)
    (k₁ k₂ : Tree (thrSigF 𝔸 Fml S).R X) (r : 𝔸 → 𝔸 → Tree (thrSigF 𝔸 Fml S).R X) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- before the first `fork` -/
  | start {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} {p : Part 𝔸 W Fml} :
      D' ⊆ D → D₀ ⊆ D →
      Known E D (⟨T, FMap.single t
        (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b, p), tk, out, rest⟩ :
          Cfg 𝔸 S W Fml X) q →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D'
        (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p →
      FFRel M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r 2
        (D, ⟨T, FMap.single t
          (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b, p), tk, out, rest⟩, q)
        (D', ⟨T, FMap.single t
          (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b, p), tk, out, rest⟩, q)
  /-- between the two -/
  | mid {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X}
      {q : E.Q} {a b' : 𝔸} {pp pp' pc ps : Part 𝔸 W Fml} :
      FreshRel E D₀ {b'} u (D, σ, q) → D' ⊆ D →
      FJThr b' t Q₂ (forkN P₂ Q₂ k₂ fun b => r a b) (r a b') k₂ pp pp' pc ps σ τ →
      pc ∈ sem P₂ → Fits sem τ (E.part q) →
      FFRel M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r 1 u (D', τ, q)
  /-- after the second -/
  | done {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : RenRel E D₀ u v →
      FFRel M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r 0 u v

end FF

end Pool

end SSA
