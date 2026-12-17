module

public import Silmaril.SSA.KrishnaswamiPoolSides.Thread.PoolSides.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolFit.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesOne.lean
   Revision 289d585a765bc1737371ed5ef57352dee26cf747. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- One-way exclusion. `A` selects thread ids. `NB` records new entries on the other side. Every outbox
id is old. A fresh running entry may rely on its retained token instead of a bound on all models of its
postcondition. -/
structure SidesOne (sem : Fml → Set (Part 𝔸 W Fml)) (E : _root_.SSA.Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q]
    (D₀ A NB : Finset 𝔸) (s : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop where
  known : Known E s.1 s.2.1 s.2.2
  d₀ : D₀ ⊆ s.1
  a : A ⊆ s.1
  nb : NB ⊆ s.1
  nbD : Disjoint NB D₀
  aNB : Disjoint A NB
  out : s.2.1.out.dom ⊆ D₀
  thrA : ∀ t c p, s.2.1.pool.val t = some (c, p) → t ∈ A → Disjoint (tk p) NB
  lkF : ∀ n φ e, s.2.1.lk.val n = some (φ, e) → n ∉ NB → ∀ r ∈ sem φ, Disjoint (tk r) NB
  thF : ∀ n φ e, s.2.1.th.val n = some (φ, e) → n ∉ NB →
    (∀ r ∈ sem φ, Disjoint (tk r) NB) ∨ (n ∉ D₀ ∧ n ∈ A ∧ s.2.1.tok.val n ≠ none ∧ e = .running)

end SSA.SC.Pool

namespace SSA.Pool
export _root_.SSA.SC.Pool (SidesOne)
end SSA.Pool

namespace SSA.Pool.SidesOne
export _root_.SSA.SC.Pool.SidesOne (mk known d₀ a nb nbD aNB out thrA lkF thF)
end SSA.Pool.SidesOne
