module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLocalFirst.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolUntil.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolShows.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# What a state of a pool shows, another shows, up to the names that are not known (theorems.md (L2))

The order `PoolLe` is between two pools from the same names known.  The proofs of the laws
`fork-first` and `fork-past` go through states that know other names: a thread runs first
(`local_first`), and the other side makes a name then.  The order here is between two states, each
with its names known, and it is up to a renaming that fixes the names that the first knows.

* `Shown Φ d`: what a finite run may show, by coming to a state in `Φ` and diverging there if `d`: `Φ`
  is of states with no thread, or of the states of the environment only, and of these only if `d`.
* `UpTo D Φ`: `Φ`, up to a renaming that fixes `D`.
* `ShLe M sem E u v`: what the state `u` shows, `v` shows up to a renaming that fixes the names that `u`
  knows.
* `ShLe.of_poolLe`, `ShLe.poolLe`: it is the order between pools, for two states that know the same
  names, of which the second has its names known.
* `ShLe.trans`, `ShLe.of_reach`, `ShLe.fewer`, `ShLe.more`: the order is transitive, where the names
  known grow; the second state may be one that comes to a state above; it may know fewer names;
  and a state whose names are known is below itself knowing more.
* `ShLe.of_runsFirst`: a pool whose thread runs first (`RunsFirst`) is below a state that all the
  pools after those steps are below.
* `Sys.Lead U V R Sw`: the relation `R` is kept by the moves of `U`, which `V` has too, and a step of `U`
  from a state in `R` takes the two to states in `Sw`, with no step of `V`.
* `ShLe.of_lead`: two states in such a relation, where states in `Sw` are in the order, are in the
  order.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Sys

variable {St St' : Type*}

/-- The relation `R` is kept by the moves of `U`, which `V` has too; a step of `U` from a state in `R`
takes the two to states in `Sw`, with no step of `V`; and no state in `R` is at `⊥`. -/
structure Lead (U : Sys St) (V : Sys St') (R Sw : St → St' → Prop) : Prop where
  /-- a step is the switch -/
  step : ∀ u v u', R u v → U.step u u' → Sw u' v
  /-- a move is a move, marked if the first is -/
  move : ∀ u v b u', R u v → U.move u b u' →
    ∃ b' v', V.move v b' v' ∧ (b = true → b' = true) ∧ R u' v'
  /-- no state is at `⊥` -/
  bot : ∀ u v, R u v → ¬ U.bot u

end Sys

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q]

/-- What a finite run may show, by coming to a state in `Φ` and diverging there if `d`: `Φ` is of states
with no thread, or of the states of the environment only, and of these only if `d`. -/
def Shown (Φ : Cfg 𝔸 S W Fml X × E.Q → Prop) (d : Bool) : Prop :=
  (∀ σ' q', Φ (σ', q') → σ'.pool.dom = ∅ ∨ ∀ σ'', Φ (σ'', q')) ∧
    (d = true → ∀ σ' σ'' q', Φ (σ', q') → Φ (σ'', q'))

/-- `Φ`, up to a renaming that fixes `D`. -/
def UpTo (D : Finset 𝔸) (Φ : Cfg 𝔸 S W Fml X × E.Q → Prop) (x : Cfg 𝔸 S W Fml X × E.Q) : Prop :=
  ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ Φ (π • x)

/-- **What the state `u` shows, the state `v` shows**, up to a renaming that fixes the names that `u`
knows: that a finite run comes to a state in `Φ`, and diverges there if `d`; and that a run is
infinite. -/
structure ShLe (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop where
  /-- a finite run -/
  fin : ∀ (Φ : Cfg 𝔸 S W Fml X × E.Q → Prop) (d : Bool), Shown Φ d →
    (sys M sem E).Fin (fun w => Φ w.2) d u → (sys M sem E).Fin (fun w => UpTo u.1 Φ w.2) d v
  /-- an infinite run -/
  inf : (sys M sem E).Inf u → (sys M sem E).Inf v

end Pool

end SSA
