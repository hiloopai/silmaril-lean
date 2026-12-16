module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Triple.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Triple.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

theorem proof_vstar_pure_right {A : VAssn 𝔸 Fam Fml} {φ : Prop} {V : RA.View 𝔸} :
    vstar A (vpure 𝔸 Fam Fml φ) V ⊆ A V := by
  rintro p ⟨a, e, hj, ha, -, rfl⟩
  have e := join_func (join_emp a) hj
  rw [← e]
  exact ha

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml) {X : Type} [Nominal 𝔸 X]

variable {semR app} {s s' : Finset 𝔸} {A A' : VAssn 𝔸 Fam Fml}
  {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} {B B' : X → VAssn 𝔸 Fam Fml}

theorem Protocols.ATriple.proof_frame {F : VAssn 𝔸 Fam Fml} (hF : F.Mono) (h : Protocols.ATriple semR app s A c B) :
    Protocols.ATriple semR app s (vstar A F) c fun x => vstar (B x) F := by
  rintro D V p hs hV ⟨a, f, hj, ha, hf⟩
  exact (RSafeX.frame_sem viewGrowsC hF (h D V a hs hV ha) hj hf).conseq
    (fun _ y ⟨p', f', hj', hq, hf'⟩ => ⟨p', f', hj', hq, hf'⟩)
    fun _ y ⟨_, _, _, hq, _⟩ => hq

theorem Protocols.ATriple.proof_dagger {Y : Type} [Nominal 𝔸 Y]
    {c : X → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Y ⊕ X)} (hc : FunSupports (↑s : Set 𝔸) c)
    {J : X → VAssn 𝔸 Fam Fml} {B : Y → VAssn 𝔸 Fam Fml}
    (h : ∀ x, Protocols.ATriple semR app (s ∪ supp x) (J x) (c x) (Sum.elim B J)) (x : X) :
    Protocols.ATriple semR app (s ∪ supp x) (J x) (Tree.dagger c x) B := fun D V p hs hV hp =>
  RSafeX.dagger hc (Q := retPost B) (J := retPost J)
    (fun D x V p hsD hx hV hm =>
      (h x D V p (Finset.union_subset hsD (supp_of_supports_ret hx)) hV hm).conseq
        (fun _ y hy => by
          obtain ⟨z, V', p'⟩ := y
          cases z with
          | inl y => exact hy
          | inr x => exact hy)
        fun _ => subset_rfl)
    (Finset.subset_union_left.trans hs) (supports_ret_of (Finset.subset_union_right.trans hs)) hV hp

end Atomic

end RAV

end SSA
