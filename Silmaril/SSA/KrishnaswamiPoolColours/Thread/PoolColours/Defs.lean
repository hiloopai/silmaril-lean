module

public import Silmaril.SSA.KrishnaswamiPoolRounds.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolColours.lean
   Revision e274cab7fdcc7258dbd1e2fc2fb546ba56e51269. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}

/-- A round begun, with its reading: the start of the round, and the state now of the pool of the round
beside the environment that goes on. -/
abbrev Rd (𝔸 : Type u) [DecidableEq 𝔸] (S : ActSig.{u}) (W : Type u) [NomSepAlg 𝔸 W]
    (Fml Y A Q : Type u) : Type u :=
  RStart 𝔸 S W Fml Y A Q × (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × Q))

/-- **The colours.**  `L` is the list of the rounds begun at the state `u`, in their order.

* `last`: the thread `t` of the loop is a thread of the pool of the last reading only.
* `apart`: the pools of the readings are apart two by two.
* `cover`: each thread of `u` is a thread of the pool of a reading, or it is `t` and the loop has ended:
  `t` is at a result. -/
structure Colours {Q : Type u} (t : 𝔸) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × Q)
    (L : List (Rd 𝔸 S W Fml Y A Q)) : Prop where
  /-- the thread of the loop is a thread of the last reading only -/
  last : ∀ e ∈ L.dropLast, t ∉ e.2.2.1.pool.dom
  /-- the pools of the readings are apart -/
  apart : L.Pairwise fun e e' => Disjoint e.2.2.1.pool.dom e'.2.2.1.pool.dom
  /-- each thread of the state has a colour -/
  cover : ∀ s ∈ u.2.1.pool.dom, (∃ e ∈ L, s ∈ e.2.2.1.pool.dom) ∨
    (s = t ∧ ∃ y p, u.2.1.pool.val t = some (Tree.ret y, p))

end SSA.SC.Pool
