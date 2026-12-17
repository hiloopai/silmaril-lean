module

public import Silmaril.SSA.Refinement.RunUniformity.Stuck.Thms
public import Silmaril.SSA.Krishnaswami.Run.Sim.Thms

/-!
# Replacing a conversion equivalent on runs to a map of states

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.Pool.RunUniformity

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

/-- A tree implementing a function at the invariant. Safety supplies
the target postcondition for continuations. The equation tests all
five observations and the map cannot depend on the part. -/
structure Represents (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (h : A → Tree (thrSigF 𝔸 Fml S).R A') (τ : A → A') : Prop where
  support : FunSupports (↑sd : Set 𝔸) h
  safe : ∀ D a p, sd ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
    (a, p) ∈ J D → M.SafeDRev sem J' (fun _ => ∅) D (h a) p
  equiv : ∀ D a p, sd ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
    (a, p) ∈ J D → EquivRet M sem D (h a) (Tree.ret (τ a)) p

end SSA.Pool.RunUniformity
