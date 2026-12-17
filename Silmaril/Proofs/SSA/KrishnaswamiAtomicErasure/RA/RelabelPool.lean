module

public import Silmaril.SSA.KrishnaswamiRuns.RA.RelabelPool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/RelabelPool.lean
   Revision 689b6d0ecb6b53ec173fd19382d91d3a749f3f63. See docs/ssa/ssa-v2/krishnaswami-atomic-erasure.md. -/

public section

namespace SSA

open Nom SepAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] {S S' : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {X : Type} [Nominal 𝔸 X]

variable {f : ActSig.Hom 𝔸 S S'} {hf : f.RetBij} {σ : St 𝔸 S X} {τ : St 𝔸 S' X}

section Erases

variable [Infinite 𝔸] {Mem : Type} [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem}
  {G : S.Kind → Prop} {PR : Set (RA.View 𝔸 × Mem)} {QR : Set (X × RA.View 𝔸 × Mem)}

theorem RPoolTripleV.proof_erases (hE : MR.Equivariant) (hG : RStutters MR G) {σ τ : St 𝔸 S X}
    (h : PErases G σ τ) (ht : RPoolTripleV MR σ PR QR) : RPoolTripleV MR τ PR QR := by
  intro V p g m hp hj
  obtain ⟨hnf, hex⟩ := ht V p g m hp hj
  have hc : RErases G (σ, Views.init V) (τ, Views.init V) := ⟨h, Views.Same.refl _⟩
  refine ⟨(hc.outR_eq hE hG hnf).2, fun B x V' m' he F => ?_⟩
  obtain ⟨B₀, x₀, V₀, m₀, he₀, heq⟩ := hc.exitsV_left hE hG hnf he
  obtain ⟨B₁, x₁, V₁, p', m₁, heq₁, rest⟩ := hex B₀ x₀ V₀ m₀ he₀ F
  exact ⟨B₁, x₁, V₁, p', m₁, heq.trans heq₁, rest⟩

theorem RPoolTripleTotalV.proof_erases (hE : MR.Equivariant) (hG : RStutters MR G) {σ τ : St 𝔸 S X}
    (h : PErases G σ τ) (ht : RPoolTripleTotalV MR σ PR QR) : RPoolTripleTotalV MR τ PR QR := by
  refine ⟨ht.1.proof_erases hE hG h, fun V p g m hp hj => ?_⟩
  obtain ⟨hnd, hndl⟩ := ht.2 V p g m hp hj
  have hnf := (ht.1 V p g m hp hj).1
  have hc : RErases G (σ, Views.init V) (τ, Views.init V) := ⟨h, Views.Same.refl _⟩
  refine ⟨fun hd => hnd (hc.diverges_left hE hG hnf hd), fun hd => ?_⟩
  obtain ⟨n, hn⟩ := hd.deadlocksIn
  rcases RErases.deadlocks_left hE hG n _ _ m hc hnf hn with h1 | h1
  · exact hndl h1
  · exact hnd h1

end Erases

end RAV

end SSA
