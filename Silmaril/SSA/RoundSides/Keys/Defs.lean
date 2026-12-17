module

public import Silmaril.SSA.KrishnaswamiTokNamed.Thread.PoolTokNamed.Thms

/-! Neel Krishnaswami's proposed (F⁺) for SC rounds, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 at `6c4d10a5`.
Independent formalization. See [attribution](../../../../NOTICES/KrishnaswamiSSA/README.md). -/

@[expose] public section

namespace SSA.Pool.RoundSides

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]

/-- Entries for which the part has a handle, any share of a lock, or a run token.
Names occurring only in a stored value or inside a token formula do not count. -/
def keys (p : Part A W F) : Finset A := p.2.1.dom ∪ p.2.2.1.dom ∪ p.2.2.2.dom

/-- The part's token keys occur among the formula's names. We do not
need the larger bound on the support of the full tokens. -/
def NamedKeys (sem : F → Set (Part A W F)) : Prop :=
  ∀ φ p, p ∈ sem φ → keys p ⊆ supp φ

/-- (F⁺) The token keys are the same in every pair of models of a formula.
This is a uniqueness condition. It does not supply a satisfying part. -/
def FixedKeys (sem : F → Set (Part A W F)) : Prop :=
  ∀ φ p q, p ∈ sem φ → q ∈ sem φ → keys p = keys q

end SSA.Pool.RoundSides
