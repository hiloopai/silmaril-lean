module

import Silmaril.SSA.LazyReach.Thms

/-! Independent client for Neel Krishnaswami’s proposed finite step back.
See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/lazy-reach.md. -/

namespace SSA.Pool.LazyReach.Clients

open Nom
open SSA.SC.Pool (LibSt)
open SSA.V710257e1.SC.Pool
open scoped ProdAlg

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y} {F : E.Q → Prop}
  {own : W → Finset 𝔸} {G D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Z}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}

/-- From the usual reachable-state conditions and an ordinary endpoint, use
Krishnaswami's stronger entry theorem for the same list and renamed rest. -/
theorem fromRenamedRest (H : BackHyp M sem E fz own G)
    (eqv : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (start : BackStart M sem E own G Rs F D σ x)
    (apart : Disjoint σ.pool.dom x.env.pool.out.dom)
    (reach : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) (D', σ', Sum.inl x'))
    (out : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) v →
      v.2.1.out = FMap.empty)
    (safe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) v →
      SafeActs M v.2.1)
    (bot : σ'.AtBot) :
    let bs := x'.bound
    let τ := (bdPerm bs • x.pool).withTbl σ.toTbl
    let d := D ∪ (bs.map Prod.snd).toFinset
    ∃ o, LibOk E G o ∧ Known (SC.Pool.Env.liberal M sem E F) d τ o ∧
      ∃ t', (sys M sem (SC.Pool.Env.liberal M sem E F)).Reach (d, τ, o) t' ∧ t'.2.2.pool.AtBot := by
  have path := Path.of_reach reach out safe
  obtain ⟨pr, run⟩ := back_reach H path start.known (start.inv H) rfl bot
  obtain ⟨o, rel, kn, _, ok⟩ := start.target_ok H eqv path.1 apart pr
  obtain ⟨_, t', steps, _, hit⟩ := run (_, _, o) rel
  exact ⟨o, ok, kn, t', steps, hit⟩

end SSA.Pool.LazyReach.Clients
