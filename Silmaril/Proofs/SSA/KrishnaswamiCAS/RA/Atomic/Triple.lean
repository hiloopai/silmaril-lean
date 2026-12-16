module

public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Triple.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Triple.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

theorem proof_supports_opA {k : (asig 𝔸).Kind} {v : (asig 𝔸).Arg k} {D : Finset 𝔸}
    (hv : supp (𝔸 := 𝔸) v ⊆ D) : Supports (↑D : Set 𝔸) (opA Fml k v) := by
  have h : Supports (↑D : Set 𝔸) (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) := fun π hπ => by
    show (⟨.inl k, π • v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) = ⟨.inl k, v⟩
    rw [smul_eq_of_fixes_supp fun a ha => hπ a (hv ha)]
  exact Tree.supports_op h

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml) {X : Type} [Nominal 𝔸 X]

variable {semR app} {s s' : Finset 𝔸} {A A' : VAssn 𝔸 Fam Fml}
  {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} {B B' : X → VAssn 𝔸 Fam Fml}

theorem proof_supp_of_supports_ret {x : X} {D : Finset 𝔸}
    (h : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X)) :
    supp (𝔸 := 𝔸) x ⊆ D :=
  supp_subset fun π hπ => Tree.ret_inj ((Tree.smul_ret π x).symm.trans (h π hπ))

theorem proof_supports_ret_of {x : X} {D : Finset 𝔸} (h : supp (𝔸 := 𝔸) x ⊆ D) :
    Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) := fun π hπ => by
  rw [Tree.smul_ret, smul_eq_of_fixes_supp fun a ha => hπ a (h ha)]

theorem ATriple.proof_frame {F : VAssn 𝔸 Fam Fml} (hF : F.Mono) (h : ATriple semR app s A c B) :
    ATriple semR app s (vstar A F) c fun x => vstar (B x) F := by
  rintro D V p hs hV ⟨a, f, hj, ha, hf⟩
  exact (RSafeX.frame_sem viewGrowsC hF (h D V a hs hV ha) hj hf).conseq
    (fun _ y ⟨p', f', hj', hq, hf'⟩ => ⟨p', f', hj', hq, hf'⟩)
    fun _ y ⟨_, _, _, hq, _⟩ => hq

theorem ATriple.proof_dagger {Y : Type} [Nominal 𝔸 Y]
    {c : X → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Y ⊕ X)} (hc : FunSupports (↑s : Set 𝔸) c)
    {J : X → VAssn 𝔸 Fam Fml} {B : Y → VAssn 𝔸 Fam Fml}
    (h : ∀ x, ATriple semR app (s ∪ supp x) (J x) (c x) (Sum.elim B J)) (x : X) :
    ATriple semR app (s ∪ supp x) (J x) (Tree.dagger c x) B := fun D V p hs hV hp =>
  RSafeX.dagger hc (Q := retPost B) (J := retPost J)
    (fun D x V p hsD hx hV hm =>
      (h x D V p (Finset.union_subset hsD (proof_supp_of_supports_ret hx)) hV hm).conseq
        (fun _ y hy => by
          obtain ⟨z, V', p'⟩ := y
          cases z with
          | inl y => exact hy
          | inr x => exact hy)
        fun _ => subset_rfl)
    (Finset.subset_union_left.trans hs) (proof_supports_ret_of (Finset.subset_union_right.trans hs)) hV hp

end Atomic

end RAV

end SSA
