module

public import Silmaril.SSA.RAMovingFrame.Defs

/-!
# One-way loop transport

Adapted from Neel Krishnaswami, *ssa-v2*, Run.IterAgree.
See NOTICES/KrishnaswamiSSA. The body triple here is for the specification.
-/

public section

universe u

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom Machine
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

private theorem fixedExit (hE : M.Equivariant) {e e' : Tree S.R Z} {P : Set W}
    (hA : M.Refines e e' P) {h g w : W} (hh : h ∈ P) (hj : SepAlg.Join h g w)
    (hnf : ¬ M.Faults e' w) {B : Finset 𝔸} {z : Z} {w' : W} (hex : M.Exits e w B z w')
    (D : Finset 𝔸) :
    ∃ B₁ z₁ w₁, M.Exits e' w B₁ z₁ w₁ ∧ Res.mk B (z, w') = Res.mk B₁ (z₁, w₁) ∧
      Disjoint B₁ D := by
  obtain ⟨B₀, z₀, w₀, hx₀, heq⟩ :=
    ((hA h hh g w hj).resolve_left hnf).2.1 _ ⟨B, z, w', hex, rfl⟩
  obtain ⟨B₁, z₁, w₁, hx₁, heq₁, hdis⟩ := hx₀.exists_rep_disjoint hE D
  exact ⟨B₁, z₁, w₁, hx₁, heq.trans heq₁, hdis⟩

section Dagger

variable {c c' : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)} {I : Set (X × W)}
  {sc sc' sQ sQI D : Finset 𝔸} {g : W}

private theorem fixedRounds (hE : M.Equivariant) (hI : M.NoInvent)
    (hcs' : FunSupports (↑sc' : Set 𝔸) c') (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c' x) {h | (x, h) ∈ I} (sumPost Q I))
    (hcc : ∀ x, M.Refines (c x) (c' x) {h | (x, h) ∈ I}) (hD : supp g ∪ sQI ∪ sc' ⊆ D)
    {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸} {y : Y} (h : M.RExits c D e w B y w') :
    ∀ x, e = c x → (∃ h, SepAlg.Join h g w ∧ (x, h) ∈ I) →
      M.ExitsTo (Tree.dagger c' x) w (Res.mk B (y, w')) := by
  have hd' := hcs'.resume
  have hDg : supp g ∪ sQI ⊆ D := Finset.subset_union_left.trans hD
  have hDc : sc' ⊆ D := Finset.subset_union_right.trans hD
  have key : ∀ {x : X} {w : W} {B : Finset 𝔸} {z : Y ⊕ X} {w₁ : W} {B₂ : Finset 𝔸} {y₂ : Y}
      {w₂ : W}, (∃ h, SepAlg.Join h g w ∧ (x, h) ∈ I) → M.Exits (c x) w B z w₁ → Disjoint B D →
      M.Exits (Sum.elim Tree.ret (Tree.dagger c') z) w₁ B₂ y₂ w₂ →
      M.ExitsTo (Tree.dagger c' x) w (Res.mk (B ∪ B₂) (y₂, w₂)) := by
    rintro x w B z w₁ B₂ y₂ w₂ ⟨h₀, hj, hm⟩ hex hB hex₂
    have hm' : h₀ ∈ {h | (x, h) ∈ I} := hm
    obtain ⟨B₁, z₁, w₁', hx₁, heq, hdis₁⟩ :=
      fixedExit hE (hcc x) hm' hj (hc x h₀ hm' g w hj).1 hex D
    obtain ⟨B'', y'', w''', h3, heq3⟩ :=
      hex₂.transport hE hI hd' heq (hB.mono_right hDc) (hdis₁.mono_right hDc)
    refine ⟨_, _, _, ?_, heq3⟩
    rw [Tree.dagger_fix]
    exact hx₁.bind hd' (hdis₁.mono_right hDc) h3
  induction h with
  | @done e w w' B y h hB =>
    rintro x rfl hgood
    have := key hgood h hB (Exits.ret y w')
    rwa [Finset.union_empty] at this
  | @next e w w₁ w' B B' x' y h hB _ ih =>
    rintro x rfl ⟨h₀, hj, hm⟩
    have hm' : h₀ ∈ {h | (x, h) ∈ I} := hm
    obtain ⟨h₁, hj₁, hm₁⟩ := ((hcc x).triple (hc x)).exits hQI hm' hj h (hB.mono_right hDg)
    obtain ⟨B₂, y₂, w₂, hex₂, heq₂⟩ := ih x' rfl ⟨h₁, hj₁, hm₁⟩
    have := key ⟨h₀, hj, hm⟩ h hB hex₂
    rwa [← Res.nu_mk, ← heq₂, Res.nu_mk] at this

private theorem fixedDiv (hE : M.Equivariant)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c' x) {h | (x, h) ∈ I} (sumPost Q I))
    (hcc : ∀ x, M.Refines (c x) (c' x) {h | (x, h) ∈ I}) (hD : supp g ∪ sQI ∪ sc ⊆ D)
    {x : X} {w : W} (h : M.LoopDiverges c D x w) (hgood : ∃ h, SepAlg.Join h g w ∧ (x, h) ∈ I) :
    M.LoopDiverges c' D x w := by
  have hDg : supp g ∪ sQI ⊆ D := Finset.subset_union_left.trans hD
  have hDc : sc ⊆ D := Finset.subset_union_right.trans hD
  refine ⟨fun x w => (∃ h, SepAlg.Join h g w ∧ (x, h) ∈ I) ∧ M.LoopDiverges c D x w,
    ⟨hgood, h⟩, ?_⟩
  rintro x w ⟨⟨h₀, hj, hm⟩, hl⟩
  have hm' : h₀ ∈ {h | (x, h) ∈ I} := hm
  have hnf := (hc x h₀ hm' g w hj).1
  rcases hl.unfold with h1 | ⟨B, x', w₁, hex, hB, hl'⟩
  · exact Or.inl (((hcc x h₀ hm' g w hj).resolve_left hnf).2.2 h1)
  · obtain ⟨B₁, z₁, w₁', hx₁, heq, hdis₁⟩ := fixedExit hE (hcc x) hm' hj hnf hex D
    obtain ⟨π, hπ, hfix, -, -⟩ := Res.exists_perm_of_mk_eq heq D hB hdis₁
    have e1 : π • (Sum.inr x' : Y ⊕ X) = z₁ := congrArg Prod.fst hπ
    have e2 : π • w₁ = w₁' := congrArg Prod.snd hπ
    subst e1 e2
    have hx₁' : M.Exits (c' x) w B₁ (Sum.inr (π • x')) (π • w₁) := hx₁
    obtain ⟨h₁, hj₁, hm₁⟩ :=
      (hc x).exits hQI hm' hj hx₁' (hdis₁.mono_right hDg)
    exact Or.inr ⟨B₁, π • x', π • w₁, hx₁', hdis₁, ⟨h₁, hj₁, hm₁⟩, hl'.smul hE hcs hfix hDc⟩

private theorem fixedBoth (hE : M.Equivariant) (hI : M.NoInvent)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hcs' : FunSupports (↑sc' : Set 𝔸) c')
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c' x) {h | (x, h) ∈ I} (sumPost Q I))
    (hcc : ∀ x, M.Refines (c x) (c' x) {h | (x, h) ∈ I}) {x : X} {h w : W} (hh : (x, h) ∈ I)
    (hj : SepAlg.Join h g w) :
    (∀ o, M.ExitsTo (Tree.dagger c x) w o → M.ExitsTo (Tree.dagger c' x) w o) ∧
      (M.Diverges (Tree.dagger c x) w → M.Diverges (Tree.dagger c' x) w) := by
  constructor
  · rintro o ⟨B, y, w', hex, rfl⟩
    obtain ⟨B₁, y₁, w₁, hr, heq⟩ := hex.rounds hE hcs
      (D := supp g ∪ sQI ∪ sc ∪ sc' ∪ supp x) (by
        intro a; simp only [Finset.mem_union]; tauto)
    rw [heq]
    exact fixedRounds hE hI hcs' hQI hc hcc (by
      intro a; simp only [Finset.mem_union]; tauto) hr x rfl ⟨h, hj, hh⟩
  · intro hdiv
    exact (fixedDiv hE hcs hQI hc hcc
      (by intro a; simp only [Finset.mem_union]; tauto)
      (hdiv.rounds hE hcs (supp g ∪ sQI ∪ sc ∪ sc')) ⟨h, hj, hh⟩).diverges hE hcs'
      (by intro a; simp only [Finset.mem_union]; tauto)

theorem refines_dagger (hE : M.Equivariant) (hI : M.NoInvent)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hcs' : FunSupports (↑sc' : Set 𝔸) c')
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c' x) {h | (x, h) ∈ I} (sumPost Q I))
    (hcc : ∀ x, M.Refines (c x) (c' x) {h | (x, h) ∈ I}) (x : X) :
    M.Refines (Tree.dagger c x) (Tree.dagger c' x) {h | (x, h) ∈ I} := by
  intro h hh g w hj
  have tr := Triple.dagger hE hcs hQ hQI (fun x => (hcc x).triple (hc x)) x
  exact .inr ⟨(tr h hh g w hj).1, fixedBoth hE hI hcs hcs' hQI hc hcc hh hj⟩

end Dagger

end Silmaril.Proofs.SSA.RAMovingFrame
