module

public import Silmaril.SSA.KrishnaswamiDec16.RA.SafeLaws.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Safe.Thms
public import Silmaril.SSA.Krishnaswami599.RA.Safe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafeLaws.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X]

/-- One unfolding above a view, for a machine whose steps do not lower the view. -/
theorem RSafeDF.above_map599 (hmono : ViewGrows MR) {R R' : RSafeRel 𝔸 S Mem Fml X}
    {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V V₀ : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}
    (hF : RSafeDF MR semR R Q Sp D V c p) (hV : V₀ ≤ V)
    (hmain : ∀ D' V' c' p', V₀ ≤ V' → R Q Sp D' V' c' p' →
      R' (abovePostR Q V₀) (aboveStopR Sp V₀) D' V' c' p')
    (hchild : ∀ (Qf : Fml) D' V' c' p', R (fun _ => ∅) (stopPost semR Qf) D' V' c' p' →
      R' (fun _ => ∅) (stopPost semR Qf) D' V' c' p') :
    RSafeDF MR semR R' (abovePostR Q V₀) (aboveStopR Sp V₀) D V c p :=
  RSafeDF.above_map hmono hF hV hmain hchild

end RAV

end SSA
