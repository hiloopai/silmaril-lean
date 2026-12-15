module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRo.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolRoCut.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {Fml : Type u} [Nominal 𝔸 Fml] {D : Finset 𝔸} {h : W}

theorem proof_cut_duplicate_ro (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {c : Tree (thrSigF 𝔸 Fml S).R X}
    {r : X → X → Tree (thrSigF 𝔸 Fml S).R Z} (hc : Supports (↑D : Set 𝔸) c)
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × X => r z.1 z.2) (hh : supp h ⊆ D)
    (hro : M.RoSeg D c h) :
    M.AgreeNom D (Tree.cut (Tree.bind c fun x => Tree.bind c fun y => r x y))
      (Tree.cut (Tree.bind c fun x => r x x)) h := by
  have hd₁ : FunSupports (↑D : Set 𝔸) fun x => Tree.bind c fun y => r x y :=
    funSupports_bind_snd hc hr
  have hd₂ : FunSupports (↑D : Set 𝔸) fun x => r x x := funSupports_diag hr
  rcases hro.cases hE hW hP hc hh with h0 | ⟨x, hx⟩
  · exact (cut_bind_bot hE hI hW hc hh hd₁ h0).trans (cut_bind_bot hE hI hW hc hh hd₂ h0).symm
  · have hdx : FunSupports (↑D : Set 𝔸) fun y => r x y := fun π hπ y => by
      have h1 : π • r x y = r (π • x) (π • y) := hr π hπ (x, y)
      rwa [supports_of_agree_inl hI hW hc hh hx π hπ] at h1
    exact ((cut_bind_ret hE hI hW hc hh hd₁ hx).trans (cut_bind_ret hE hI hW hc hh hdx hx)).trans
      (cut_bind_ret hE hI hW hc hh hd₂ hx).symm

theorem proof_cut_commute_ro (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {c₁ : Tree (thrSigF 𝔸 Fml S).R X}
    {c₂ : Tree (thrSigF 𝔸 Fml S).R Y} {r : X → Y → Tree (thrSigF 𝔸 Fml S).R Z}
    (hc₁ : Supports (↑D : Set 𝔸) c₁) (hc₂ : Supports (↑D : Set 𝔸) c₂)
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × Y => r z.1 z.2) (hh : supp h ⊆ D)
    (hro₁ : M.RoSeg D c₁ h) (hro₂ : M.RoSeg D c₂ h) :
    M.AgreeNom D (Tree.cut (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y))
      (Tree.cut (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y)) h := by
  have hd₁ : FunSupports (↑D : Set 𝔸) fun x => Tree.bind c₂ fun y => r x y :=
    funSupports_bind_snd hc₂ hr
  have hd₂ : FunSupports (↑D : Set 𝔸) fun y => Tree.bind c₁ fun x => r x y :=
    funSupports_bind_fst hc₁ hr
  have hl : ∀ {x : X}, M.AgreeNom D (Tree.cut c₁) (Tree.ret (Sum.inl x)) h →
      FunSupports (↑D : Set 𝔸) fun y => r x y := fun {x} hx π hπ y => by
    have h1 : π • r x y = r (π • x) (π • y) := hr π hπ (x, y)
    rwa [supports_of_agree_inl hI hW hc₁ hh hx π hπ] at h1
  have hrt : ∀ {y : Y}, M.AgreeNom D (Tree.cut c₂) (Tree.ret (Sum.inl y)) h →
      FunSupports (↑D : Set 𝔸) fun x => r x y := fun {y} hy π hπ x => by
    have h1 : π • r x y = r (π • x) (π • y) := hr π hπ (x, y)
    rwa [supports_of_agree_inl hI hW hc₂ hh hy π hπ] at h1
  rcases hro₁.cases hE hW hP hc₁ hh with h0 | ⟨x, hx⟩
  · refine (cut_bind_bot hE hI hW hc₁ hh hd₁ h0).trans (AgreeNom.symm ?_)
    rcases hro₂.cases hE hW hP hc₂ hh with h0' | ⟨y, hy⟩
    · exact cut_bind_bot hE hI hW hc₂ hh hd₂ h0'
    · exact (cut_bind_ret hE hI hW hc₂ hh hd₂ hy).trans
        (cut_bind_bot hE hI hW hc₁ hh (hrt hy) h0)
  · rcases hro₂.cases hE hW hP hc₂ hh with h0' | ⟨y, hy⟩
    · exact ((cut_bind_ret hE hI hW hc₁ hh hd₁ hx).trans
        (cut_bind_bot hE hI hW hc₂ hh (hl hx) h0')).trans
        (cut_bind_bot hE hI hW hc₂ hh hd₂ h0').symm
    · exact ((cut_bind_ret hE hI hW hc₁ hh hd₁ hx).trans
        (cut_bind_ret hE hI hW hc₂ hh (hl hx) hy)).trans
        ((cut_bind_ret hE hI hW hc₂ hh hd₂ hy).trans
          (cut_bind_ret hE hI hW hc₁ hh (hrt hy) hx)).symm

end Machine

end SSA
