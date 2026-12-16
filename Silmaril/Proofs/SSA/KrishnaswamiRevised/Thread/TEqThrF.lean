module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqThrF.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqThrF.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml}

theorem SafeDRev.proof_thrF_bind_inv {Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {a : Tree S.R X} (ha : Supports (↑D : Set 𝔸) a)
    (hs : M.SafeDRev sem Q' Sp D (Tree.bind (Tree.thrF a) d) p) :
    M.SafeDRev sem (M.contPostRev sem Q' Sp d p.2) Sp' D (Tree.thrF a) p := by
  refine ⟨fun Q₁ Sp₁ D₁ c₁ p₁ => ∃ a : Tree S.R X, Q₁ = M.contPostRev sem Q' Sp d p.2 ∧
      Sp₁ = Sp' ∧ c₁ = Tree.thrF a ∧ Supports (↑D₁ : Set 𝔸) a ∧ p₁.2 = p.2 ∧
      M.SafeDRev sem Q' Sp D₁ (Tree.bind (Tree.thrF a) d) p₁, ⟨a, rfl, rfl, rfl, ha, rfl, hs⟩, ?_⟩
  rintro _ _ D _ p₁ ⟨a, rfl, rfl, rfl, ha, hτ, hs⟩
  have hsup := Tree.thrF_supports (𝔸 := 𝔸) (Fml := Fml) ha
  rcases Tree.cases a with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, κ, rfl⟩
  · rw [Tree.thrF_bot]
    exact safeDF_botRev
  · rw [Tree.thrF_ret] at hsup hs ⊢
    rw [Tree.ret_bind] at hs
    exact safeDF_retRev hsup ⟨hτ, hs⟩
  · rw [Tree.thrF_node_mk] at hsup hs ⊢
    rw [Tree.bind_node] at hs
    refine safeDF_baseRev hsup fun g w hj => ?_
    obtain ⟨hnf, hst⟩ := hs.unfold.base k v _ rfl g w hj
    refine ⟨hnf, fun B b w' hstep hd => ?_⟩
    obtain ⟨h', hj', hr⟩ := hst B b w' hstep hd
    refine ⟨h', hj', κ b, rfl, rfl, rfl, ?_, hτ, hr⟩
    refine Tree.supports_sub_of_supports ha
      (Finset.subset_union_left.trans Finset.subset_union_left)
      ((supp_supports b).mono (Finset.coe_subset.2 fun n hn => ?_))
    refine Finset.mem_union_right _ ?_
    rw [supp_prod]
    exact Finset.mem_union_left _ hn

end Machine

end SSA
