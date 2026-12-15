module

public import Silmaril.SSA.Krishnaswami.Thread.TEqThrF.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqThrF.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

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

theorem SafeD.proof_thrF_bind_inv {Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {a : Tree S.R X} (ha : Supports (↑D : Set 𝔸) a)
    (hs : M.SafeD sem Q' Sp D (Tree.bind (Tree.thrF a) d) p) :
    M.SafeD sem (M.contPost sem Q' Sp d p.2) Sp' D (Tree.thrF a) p := by
  refine ⟨fun Q₁ Sp₁ D₁ c₁ p₁ => ∃ a : Tree S.R X, Q₁ = M.contPost sem Q' Sp d p.2 ∧
      Sp₁ = Sp' ∧ c₁ = Tree.thrF a ∧ Supports (↑D₁ : Set 𝔸) a ∧ p₁.2 = p.2 ∧
      M.SafeD sem Q' Sp D₁ (Tree.bind (Tree.thrF a) d) p₁, ⟨a, rfl, rfl, rfl, ha, rfl, hs⟩, ?_⟩
  rintro _ _ D _ p₁ ⟨a, rfl, rfl, rfl, ha, hτ, hs⟩
  have hsup := Tree.thrF_supports (𝔸 := 𝔸) (Fml := Fml) ha
  rcases Tree.cases a with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, κ, rfl⟩
  · rw [Tree.thrF_bot]
    exact safeDF_bot
  · rw [Tree.thrF_ret] at hsup hs ⊢
    rw [Tree.ret_bind] at hs
    exact safeDF_ret hsup ⟨hτ, hs⟩
  · rw [Tree.thrF_node_mk] at hsup hs ⊢
    rw [Tree.bind_node] at hs
    refine safeDF_base hsup fun g w hj => ?_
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

theorem TEq.proof_thrF_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hQ : Monotone Q') (hSp : Monotone Sp)
    {a a' : Tree S.R X} {d : X → Tree (thrSigF 𝔸 Fml S).R Y} (hp : supp p ⊆ D)
    (hL : LocksPrecise sem p) (ha : Supports (↑D : Set 𝔸) a) (ha' : Supports (↑D : Set 𝔸) a')
    (hd : FunSupports (↑D : Set 𝔸) d)
    (hs : M.SafeD sem Q' Sp D (Tree.bind (Tree.thrF a) d) p)
    (hs' : M.SafeD sem Q' Sp D (Tree.bind (Tree.thrF a') d) p)
    (hag : M.AgreeNom D a a' p.1) :
    M.TEq sem Q' Sp D (Tree.bind (Tree.thrF a) d) (Tree.bind (Tree.thrF a') d) p :=
  TEq.bind hE hI hW (monotone_contPost hQ hSp d p.2) hQ hSp hd hd subset_rfl
    (TEq.thrF hE hI hW hp ha ha' (SafeD.proof_thrF_bind_inv ha hs) (SafeD.proof_thrF_bind_inv ha' hs') hag)
    fun _ _ _ _ _ hp' hm =>
      TEq.refl hI hW hsemL hQ hSp hp' (fun ℓ cz h => hL ℓ cz (hm.1 ▸ h)) hm.2

end Machine

end SSA
