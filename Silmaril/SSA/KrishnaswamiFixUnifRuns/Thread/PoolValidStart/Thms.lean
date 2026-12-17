module

public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolValidStart.Defs
import Silmaril.Proofs.SSA.KrishnaswamiFixUnifRuns.Thread.PoolValidStart

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidStart.lean
   Revision 952a19cc2f180390b1094bccffd6788e76e9a6da.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fix-unif-runs.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **"Has a start" is kept by the permutations**, for formulas whose meaning is equivariant. -/
theorem HasStart.smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (h : HasStart S X sem D p) : HasStart S X sem D' (π • p) :=
  FixUnifProofs.smul hsem π h

/-- **A tree that is valid on runs is valid for its postcondition cut down to the parts that have a
start.**  The tree is `c ; ret`, and the rule of `;` asks the continuation `ret z` at each result
`(z, r)`: if `r` has a start, `ret z` is valid for the postcondition cut down; if not, every tree is
valid at `r`. -/
theorem ValidRuns.hasStart (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Post D₁ ⊆ Post D₂) (h : ValidRuns M sem Post Sp D c p) :
    ValidRuns M sem (fun D => {y | y ∈ Post D ∧ HasStart S X sem ∅ y.2}) Sp D c p :=
  FixUnifProofs.hasStart hW hM hE hI hsem hQ h

end Pool

end SSA

namespace SSA.SC.Pool.HasStart
export _root_.SSA.Pool.HasStart (any smul)
end SSA.SC.Pool.HasStart

namespace SSA.SC.Pool.ValidRuns
export _root_.SSA.Pool.ValidRuns (of_not_hasStart ret_mem_of_hasStart hasStart)
end SSA.SC.Pool.ValidRuns
