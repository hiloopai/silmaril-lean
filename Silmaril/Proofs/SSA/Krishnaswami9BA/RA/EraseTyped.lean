module

public import Silmaril.SSA.Krishnaswami9BA.RA.Erase.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Adequacy.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.ErasePool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/EraseTyped.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {X : Type} [Nominal 𝔸 X] {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {R : Over M Mem}
  {G : S.Kind → Prop}

theorem Over.PoolTripleV.proof_erases (hG : RStutters R.MR G) {σ τ : St 𝔸 S X} (h : PErases G σ τ)
    {PR : Set (RA.View 𝔸 × Mem)} {QR : Set (X × RA.View 𝔸 × Mem)}
    (ht : R.PoolTripleV σ PR QR) : R.PoolTripleV τ PR QR := by
  intro V p g m hp hj
  obtain ⟨hnf, hex⟩ := ht V p g m hp hj
  have hc : RErases G (σ, Views.init V) (τ, Views.init V) := ⟨h, Views.Same.refl _⟩
  refine ⟨(hc.outR_eq R.equivariant hG hnf).2, fun B x V' m' he F => ?_⟩
  obtain ⟨B₀, x₀, V₀, m₀, he₀, heq⟩ := hc.exitsV_left R.equivariant hG hnf he
  obtain ⟨B₁, x₁, V₁, p', m₁, heq₁, rest⟩ := hex B₀ x₀ V₀ m₀ he₀ F
  exact ⟨B₁, x₁, V₁, p', m₁, heq.trans heq₁, rest⟩

theorem Over.PoolTripleTotalV.proof_erases (hG : RStutters R.MR G) {σ τ : St 𝔸 S X}
    (h : PErases G σ τ) {PR : Set (RA.View 𝔸 × Mem)} {QR : Set (X × RA.View 𝔸 × Mem)}
    (ht : R.PoolTripleTotalV σ PR QR) : R.PoolTripleTotalV τ PR QR := by
  refine ⟨ht.1.proof_erases hG h, fun V p g m hp hj => ?_⟩
  obtain ⟨hnd, hndl⟩ := ht.2 V p g m hp hj
  have hnf := (ht.1 V p g m hp hj).1
  have hc : RErases G (σ, Views.init V) (τ, Views.init V) := ⟨h, Views.Same.refl _⟩
  refine ⟨fun hd => hnd (hc.diverges_left R.equivariant hG hnf hd), fun hd => ?_⟩
  obtain ⟨n, hn⟩ := hd.deadlocksIn
  rcases RErases.deadlocks_left R.equivariant hG n _ _ m hc hnf hn with h1 | h1
  · exact hndl h1
  · exact hnd h1

end RAV

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Mem : Type} [NomSepAlg 𝔸 Mem]

theorem Over.proof_withGhostT_rstutters (R₀ : RAV.Over I.mach Mem) :
    RAV.RStutters (R₀.withGhostT (TyDen I.base)).MR I.IsGhost where
  same := fun k v V m B b V' m' hk h => by
    rcases k with k | γ
    · exact hk.elim
    · obtain ⟨hB, hV, hm, -⟩ := R₀.machT_actStep_ghost.1 h
      exact ⟨hm, hV, hB⟩
  some := fun k v V m hk hne => by
    rcases k with k | γ
    · exact hk.elim
    · obtain ⟨O, hO⟩ := Option.ne_none_iff_exists'.1 (R₀.machT_ghost_ne_none.1 hne)
      obtain ⟨o, ho⟩ := Machine.withGhostT_ghost_nonempty hO
      obtain ⟨b, rfl⟩ := Machine.withGhostT_ghost_mem R₀.sc_w1 hO ho
      exact ⟨b, R₀.machT_actStep_ghost.2 ⟨rfl, rfl, rfl, O, hO, ho⟩⟩

end Ref

end SSA
