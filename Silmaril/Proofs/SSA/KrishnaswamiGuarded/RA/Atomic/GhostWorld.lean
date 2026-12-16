module

public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.GhostWorld.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/GhostWorld.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ S₁ : ActSig.{0}} {Srt : Type}
  {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Ret k)] [∀ k, Nominal 𝔸 (S₁.Arg k)] [∀ k, Nominal 𝔸 (S₁.Ret k)]
  {Mem₀ Mem : Type} [NomSepAlg 𝔸 Mem₀] [NomSepAlg 𝔸 Mem] {Fml : Type} [Nominal 𝔸 Fml]

theorem XFam.proof_ghost_comap (E : XFam 𝔸 S₁ Mem Fml) :
    XFam.comap (ghostIncl 𝔸 S₁ El W) (XFam.ghost El W E) = E := by
  funext k
  show ((E k).map (XCl.inl El W)).map (XCl.comap (ghostIncl 𝔸 S₁ El W) k) = E k
  cases E k with
  | none => rfl
  | some C => rfl

theorem proof_rSafeX_ghost_extra_iff {MG : Machine 𝔸 ((ghostSig 𝔸 S₁ El W).withView 𝔸) Mem}
    {semR : RSem 𝔸 Mem Fml} {E : XFam 𝔸 S₁ Mem Fml} {X : Type} [Nominal 𝔸 X]
    {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
    {p : Part 𝔸 Mem Fml} {k : S₁.Kind} {v : S₁.Arg k}
    {κ : (thrSigF 𝔸 Fml (ghostSig 𝔸 S₁ El W)).R ⟨.inl (.inl k), v⟩ →
      Tree (thrSigF 𝔸 Fml (ghostSig 𝔸 S₁ El W)).R X} {C : XCl 𝔸 S₁ Mem Fml k}
    (hC : E k = some C) :
    RSafeX MG semR (XFam.ghost El W E) Q Sp D V
        (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (ghostSig 𝔸 S₁ El W)).Act) κ) p ↔
      Supports (↑D : Set 𝔸)
          (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (ghostSig 𝔸 S₁ El W)).Act) κ) ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧
        C.holds v D V p fun D' V' b p' =>
          RSafeX MG semR (XFam.ghost El W E) Q Sp D' V' (κ b) p' :=
  rSafeX_extra_iff (C := XCl.inl El W C) (by
    show (E k).map (XCl.inl El W) = _
    rw [hC]
    rfl)

theorem XFam.Equiv.proof_ghost {E : XFam 𝔸 S₁ Mem Fml} (h : XFam.Equiv E) :
    XFam.Equiv (XFam.ghost El W E) := by
  intro k C hC
  rcases k with k | γ
  · obtain ⟨C₀, hC₀, rfl⟩ := Option.map_eq_some_iff.1 hC
    exact h k C₀ hC₀
  · cases hC

omit [∀ k, Nominal 𝔸 (S₁.Ret k)] in
theorem XFam.Names.proof_ghost {E : XFam 𝔸 S₁ Mem Fml} (h : XFam.Names E) :
    XFam.Names (XFam.ghost El W E) := by
  intro k C hC
  rcases k with k | γ
  · obtain ⟨C₀, hC₀, rfl⟩ := Option.map_eq_some_iff.1 hC
    exact h k C₀ hC₀
  · cases hC

theorem XFam.Forget.proof_ghost {E : XFam 𝔸 S₁ Mem Fml} (h : XFam.Forget E) :
    XFam.Forget (XFam.ghost El W E) := by
  intro k C hC
  rcases k with k | γ
  · obtain ⟨C₀, hC₀, rfl⟩ := Option.map_eq_some_iff.1 hC
    exact h k C₀ hC₀
  · cases hC

theorem proof_rSafeX_ghost_observe (hW1 : NomSepAlg.W1 𝔸 W) {MR : Machine 𝔸 (S₁.withView 𝔸) Mem}
    {erase : Mem → W} {M₀ : Machine 𝔸 S₀ W} {semR : RSem 𝔸 Mem Fml} {E : XFam 𝔸 S₁ Mem Fml}
    {X : Type} [Nominal 𝔸 X] {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸}
    {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml} {s : Srt} {𝓟 : Fam 𝔸 (El s) W} {x₀ : El s}
    {κ : (thrSigF 𝔸 Fml (ghostSig 𝔸 S₁ El W)).R ⟨.inl (.inr (.observe s)), 𝓟⟩ →
      Tree (thrSigF 𝔸 Fml (ghostSig 𝔸 S₁ El W)).R X}
    (hf : 𝓟.Functional)
    (hsup : Supports (↑D : Set 𝔸)
      (Tree.node (⟨.inl (.inr (.observe s)), 𝓟⟩ : (thrSigF 𝔸 Fml (ghostSig 𝔸 S₁ El W)).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hread : ∀ g m, Join p.1 g m → ∃ w₀ q, Join w₀ q (erase m) ∧ q ∈ 𝓟.sat x₀)
    (hκ : ∀ D', D ⊆ D' →
      RSafeX (ghostMach El MR erase M₀) semR (XFam.ghost El W E) Q Sp D' V (κ x₀) p) :
    RSafeX (ghostMach El MR erase M₀) semR (XFam.ghost El W E) Q Sp D V
      (Tree.node (⟨.inl (.inr (.observe s)), 𝓟⟩ : (thrSigF 𝔸 Fml (ghostSig 𝔸 S₁ El W)).Act) κ)
      p := by
  refine RSafeX.fold (RSafeXF.of_old (rSafeDF_base hsup hV fun g m hj => ?_) fun k v κ' e => ?_)
  · obtain ⟨w₀, q, hjq, hq⟩ := hread g m hj
    obtain ⟨O, hO, -⟩ :=
      (Machine.withGhostT_observe_mem (M₀ := M₀) (b := x₀) hW1).2 ⟨hf, w₀, q, hjq, hq⟩
    refine ⟨(ghostMach_ghost_ne_none MR erase M₀).2 (by
      rw [hO]
      exact Option.some_ne_none O), ?_⟩
    intro B b V' m' hstep _
    obtain ⟨rfl, rfl, rfl, O', hO', hb⟩ := (ghostMach_actStep_ghost hW1 MR erase M₀).1 hstep
    obtain ⟨-, w₁, q₁, hj₁, hq₁⟩ :=
      (Machine.withGhostT_observe_mem (M₀ := M₀) hW1).1 ⟨O', hO', hb⟩
    obtain rfl : b = x₀ := hf hj₁ hjq hq₁ hq
    exact ⟨p.1, hj, hκ _ (Finset.subset_union_left.trans Finset.subset_union_left)⟩
  · have ha := Tree.node_act_inj e
    rcases k with k | γ
    · cases ha
    · rfl

end RAV

end SSA
