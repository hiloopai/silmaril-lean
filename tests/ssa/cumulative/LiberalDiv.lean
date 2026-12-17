module

import Silmaril.SSA.KrishnaswamiCurrent.Thms

/-!
A Silmaril client of Neel Krishnaswami's step and bottom theorems.
At related states, autonomous divergence transfers to the merged pool
without an observer move or a hypothesis about such moves.
-/

universe u

namespace SSA.V6807f849.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} [Nominal 𝔸 Y]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

example (w1 : NomSepAlg.W1 𝔸 W) (equiv : M.Equivariant) (noInv : M.NoInvent)
    (formulas : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (named : E.Named G) {π : FinPerm 𝔸}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {m : Cfg 𝔸 S W Fml Y}
    (rel : LibJoinX M sem E G π v u m)
    (div : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Div v) :
    (sys M sem E).Div u := by
  obtain ⟨I, initial, progress⟩ := div
  refine ⟨fun z => ∃ x p c, I x ∧ LibJoinX M sem E G p x z c, ⟨v, π, m, initial, rel⟩, ?_⟩
  rintro z ⟨x, p, c, hx, hr⟩
  rcases progress x hx with bot | ⟨x', step, next⟩
  · exact .inl (libJoin_atBot hr.base bot)
  · obtain ⟨p', z', c', moved, related⟩ := libJoinX_step w1 equiv noInv formulas named hr step
    exact .inr ⟨z', moved, x', p', c', next, related⟩

end SSA.V6807f849.SC.Pool
