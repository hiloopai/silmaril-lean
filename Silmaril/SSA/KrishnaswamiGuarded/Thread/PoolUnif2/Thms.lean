module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnif2.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolLoopCong6.Thms
import Silmaril.Proofs.SSA.KrishnaswamiGuarded.Thread.PoolUnif2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnif2.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

/-- The hypotheses of uniformity are those for two loops with related states, the loop of `c'` first:
its states are related to those of the loop of `c` by `τ`. -/
theorem UnifHypRev.loopHyp_rev_via_sound (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p) :
    LoopHypFin M sem J' J Set.univ sd c' c id τ :=
  UnifHypRev.proof_loopHyp_rev_via_sound H hle

section Names

variable {J₀ : Set (A × Part 𝔸 W Fml)}

/-- The hypotheses of uniformity, with `τ` that keeps the names of the states of the invariant, are
those for two loops with related states, the loop of `c` first. -/
theorem UnifHypRev.loopHyp_via_sound (H : UnifHypRev M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      LeRev M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p) :
    LoopHypFin M sem (Machine.namesPost J₀) J' J₀ sd c c' τ id :=
  UnifHypRev.proof_loopHyp_via_sound H hJ₀ hN hle

end Names

end Pool

end SSA
