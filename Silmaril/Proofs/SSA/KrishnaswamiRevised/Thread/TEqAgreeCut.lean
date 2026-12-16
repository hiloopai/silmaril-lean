module

public import Silmaril.SSA.Krishnaswami.Thread.TEqAgreeCut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqRefl.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqAgreeCut.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem TEqRev.proof_of_agreeNom_cut (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hQ : Monotone Q) (hSp : Monotone Sp) (hp : supp p ⊆ D) (hs : M.SafeDRev sem Q Sp D c p)
    (hs' : M.SafeDRev sem Q Sp D c' p) (hag : M.AgreeNom D (Tree.cut c) (Tree.cut c') p.1) :
    M.TEqRev sem Q Sp D c c' p := by
  have hp1 : supp p.1 ⊆ D := supp_fst_sub hp
  refine TEqRev.fold ⟨hp, hs, hs', ((agreeNom_iff_relNom hE hI hW (Tree.supports_cut hs.supports)
    (Tree.supports_cut hs'.supports) hp1).1 hag).mono_exits ?_⟩
  rintro E _ D₂ q hD₂ hN hq hfit B N e h₁ q₁ B' e' ex ex' rfl
  have kn : AKnown E D₂ (Tree.cut c) p.1 q :=
    ⟨hN, (Tree.supports_cut hs.supports).mono (Finset.coe_subset.2 hD₂), hp1.trans hD₂, hq⟩
  have kn' := ex.known hI hW kn
  obtain ⟨Da, hDa, -, hta⟩ := SafeDRev.aexits (τ := p.2) hI hW ex rfl kn hD₂ hs
  rcases e with x | t
  · exact Or.inl ⟨x, rfl, rfl⟩
  · obtain ⟨hst, k, v, κ, e3⟩ := hta t rfl
    have hDG : D₂ ⊆ D₂ ∪ N ∪ (B ∪ B') := Finset.subset_union_left.trans Finset.subset_union_left
    have hsp : supp ((h₁, p.2) : Part 𝔸 W Fml) ⊆ D₂ ∪ N ∪ (B ∪ B') := by
      rw [supp_prod]
      exact Finset.union_subset (kn'.part.trans ends_sub_left)
        (((supp_snd_sub hp).trans hD₂).trans hDG)
    have hst := hst.weaken (hDa.trans (ends_sub_left (B' := B')))
      (fun _ _ h => hQ h) fun _ _ h => hSp h
    rw [e3] at hst
    refine Or.inr ⟨t, t, k, v, κ, κ, rfl, rfl, e3, e3, fun r m G' p' hg => ?_⟩
    obtain ⟨hR, hsup⟩ := hst.unfold.gives hW hsp hg
    exact TEqRev.refl hI hW (m.post_mono hQ) (m.stop_mono sem hSp) hsup hR

end Machine

end SSA
