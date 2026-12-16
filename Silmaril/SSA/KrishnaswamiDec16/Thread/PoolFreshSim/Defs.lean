module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolFreshSim.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# Runs renamed: a name kept fresh, and pools equal up to a renaming

A law in which the two sides make their names in another order (`fork-fork`) is shown by a relation
between pools that are equal up to a renaming.  The pool that follows may have made a name `b'` that
the pool that leads has not made yet.  The run that leads is renamed, as it goes, to one that never
has `b'`: neither makes it nor learns it.

* `Known.supports_whole`: the names of the whole are known.
* `FreshRel E D₀ s u v`: `v` is `u` renamed, with the names `s` known besides, and `u` renamed has no name
  of `s`.  `fresh_sim`: a run is, renamed, such a run.  It is `more_sim`, with the names that a step
  learns renamed off `s` too.  `FreshRel.known`: the names of `v` are those known but `s`.
* `RenRel E D₀ u v`: `v` is `u` renamed, with fewer names known.  `ren_sim`.
* `PoolLe.of_isim_ren`: two pools in a relation with an index that the steps and the moves keep are in
  the order, if states in the relation have the same state of the environment up to a renaming
  that fixes the names known at the start, and the same pool up to it when the first has no thread.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

/-- A state of a run, and the state of the run renamed in which the names `s` are known besides, and
are not names of the run renamed.  The renaming fixes `D₀`. -/
def FreshRel (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₀ s : Finset 𝔸)
    (u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop :=
  D₀ ⊆ u.1 ∧ Known E u.1 u.2.1 u.2.2 ∧
    ∃ π : FinPerm 𝔸, (∀ a ∈ D₀, π a = a) ∧ Disjoint (u.1.map π.toEmbedding) s ∧
      v = (u.1.map π.toEmbedding ∪ s, π • u.2.1, π • u.2.2)

/-- A state of a run, and the state renamed with fewer names known.  The renaming fixes `D₀`. -/
def RenRel (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₀ : Finset 𝔸)
    (u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop :=
  D₀ ⊆ u.1 ∧ Known E u.1 u.2.1 u.2.2 ∧
    ∃ π : FinPerm 𝔸, (∀ a ∈ D₀, π a = a) ∧ v.1 ⊆ u.1.map π.toEmbedding ∧
      v.2 = (π • u.2.1, π • u.2.2)

end Pool

end SSA
