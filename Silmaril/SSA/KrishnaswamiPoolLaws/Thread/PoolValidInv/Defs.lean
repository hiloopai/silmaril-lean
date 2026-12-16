module

public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolInv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidInv.lean
   Revision 0073283811a26494f0d9949b79fb87b73d97a6fe. See docs/ssa/ssa-v2/krishnaswami-pool-laws.md. -/

/-!
# Valid on runs, at a state (invariant-safety.md §4, (J0))

`ValidRuns` (`PoolValid.lean`) is said of a tree, at a start.  The laws of (R) are about pools in the
middle of a run.  Here is (R) of a state of a pool beside an environment: the invariant of the
simulations (`Sound`, `PoolInv.lean`) and the two other lines of (R), at each state that is reached.

* `Valid M sem E Post Sp t u`: **(R) at a state.**  Each state that the pool beside `E` reaches from `u`
  is in order (`Ok`) and is as `OkAt` asks for the thread `t`.  `Valid.sound`, `Valid.okAt`, `Valid.here`,
  `Valid.reach`, `Valid.tr`; `Valid.conseq`.
* `ValidRuns.valid`: a tree that is valid on runs gives `Valid` of each start.
  `validRuns_iff_valid`: and `ValidRuns` is that, with the support of the tree.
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

/-- **(R) at a state.**  Each state that the pool beside `E` reaches from `u` is in order, its results
are those of `t` and in `Post`, and `t` is at `stop` in it only with a part of `Sp`. -/
def Valid (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    (Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (t : 𝔸)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop :=
  (sys M sem E).Always (fun v => Ok M sem E v ∧ OkAt M sem Post Sp t v.1 v.2.1) u

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml X}
  {Post Post' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {t : 𝔸} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

namespace Valid

theorem here (h : Valid M sem E Post Sp t u) : Ok M sem E u ∧ OkAt M sem Post Sp t u.1 u.2.1 :=
  h u Relation.ReflTransGen.refl

theorem reach (h : Valid M sem E Post Sp t u) (hr : (sys M sem E).Reach u u') :
    Valid M sem E Post Sp t u' :=
  fun u'' hr' => h u'' (hr.trans hr')

theorem tr (h : Valid M sem E Post Sp t u) (ht : (sys M sem E).tr u u') :
    Valid M sem E Post Sp t u' :=
  h.reach (Relation.ReflTransGen.single ht)

/-- A valid state has the invariant of the simulations. -/
theorem sound (h : Valid M sem E Post Sp t u) : Sound M sem E u :=
  fun u' hr => (h u' hr).1

theorem okAt (h : Valid M sem E Post Sp t u) (hr : (sys M sem E).Reach u u') :
    OkAt M sem Post Sp t u'.1 u'.2.1 :=
  (h u' hr).2

/-- The rule of consequence. -/
theorem conseq (h : Valid M sem E Post Sp t u) (hQ : ∀ D, Post D ⊆ Post' D)
    (hSp : ∀ D, Sp D ⊆ Sp' D) : Valid M sem E Post' Sp' t u :=
  fun u' hr => ⟨(h u' hr).1, (h u' hr).2.nofault,
    fun s x r ho => ⟨((h u' hr).2.out s x r ho).1, hQ _ ((h u' hr).2.out s x r ho).2⟩,
    fun κ r ht => hSp _ ((h u' hr).2.stop κ r ht)⟩

end Valid

end Pool

end SSA
