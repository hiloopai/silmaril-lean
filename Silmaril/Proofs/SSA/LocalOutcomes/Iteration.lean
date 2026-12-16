module

public import Silmaril.SSA.LocalOutcomes.Composition.Thms
public import Silmaril.SSA.Krishnaswami.Run.IterAgree.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, §§6.4–6.5 of lab-assertions-theory.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.LocalOutcomes

open Nom SepAlg Machine
open scoped Pointwise

universe u

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

section Rounds

variable {c : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)} {I : Set (X × W)}
  {sc sQI D : Finset 𝔸} {g k : W}

private theorem rounds_exit (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hs : FunSupports (↑sc : Set 𝔸) c) (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (ht : ∀ x, M.Triple (c x) {p | (x, p) ∈ I} (sumPost Q I))
    (hc : ∀ x, Local M (c x) {p | (x, p) ∈ I})
    (hg : supp g ∪ supp k ⊆ D) (hq : supp g ∪ sQI ⊆ D) (hd : sc ⊆ D)
    {e : Tree S.R (Y ⊕ X)} {w u : W} {B : Finset 𝔸} {y : Y} (he : M.RExits c D e w B y u) :
    ∀ x h v, e = c x → (x, h) ∈ I → Join h g w → Join h k v →
      Disjoint B D ∧ ∃ p t, Join p g u ∧ Join p k t ∧
        M.ExitsTo (Tree.dagger c x) v (Res.mk B (y, t)) := by
  induction he with
  | @done e w u B y he hb =>
    rintro x h v rfl hm j l
    obtain ⟨p, t, ju, jt, he'⟩ := move hW (hc x h hm) j l ⟨_, _, _, he, rfl⟩ (hb.mono_right hg)
    refine ⟨hb, p, t, ju, jt, ?_⟩
    rw [Tree.dagger_fix]
    have hr : M.ExitsTo (Tree.ret y) t (Res.mk ∅ (y, t)) := ⟨_, _, _, .ret _ _, rfl⟩
    simpa only [Res.nu_mk, Finset.union_empty] using he'.bind hE hI hs.resume (hb.mono_right hd) hr
  | @next e w u z B C x' y he hb _ ih =>
    rintro x h v rfl hm j l
    obtain ⟨p, t, ju, jt, he'⟩ := move hW (hc x h hm) j l ⟨_, _, _, he, rfl⟩ (hb.mono_right hg)
    obtain ⟨p', ju', hp⟩ := (ht x).exits hQI hm j he (hb.mono_right hq)
    rw [join_cancel ju' ju] at hp
    obtain ⟨hf, q, z', jz, jz', hy⟩ := ih x' p t rfl hp ju jt
    refine ⟨Finset.disjoint_union_left.mpr ⟨hb, hf⟩, q, z', jz, jz', ?_⟩
    rw [Tree.dagger_fix]
    exact he'.bind hE hI hs.resume (hb.mono_right hd) hy

/-- Coinduct on related round boundaries. A nominal exit on the target
may use different names. Rename the entire remaining source run, fixing
both frames and the loop body. -/
private theorem rounds_div (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hs : FunSupports (↑sc : Set 𝔸) c) (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (ht : ∀ x, M.Triple (c x) {p | (x, p) ∈ I} (sumPost Q I))
    (hc : ∀ x, Local M (c x) {p | (x, p) ∈ I})
    (hg : supp g ∪ supp k ⊆ D) (hq : supp k ∪ sQI ⊆ D) (hd : sc ⊆ D)
    {x : X} {h w v : W} (hm : (x, h) ∈ I) (j : Join h g w) (l : Join h k v)
    (hv : M.LoopDiverges c D x w) : M.LoopDiverges c D x v := by
  refine ⟨fun x v => ∃ h w, (x, h) ∈ I ∧ Join h g w ∧ Join h k v ∧ M.LoopDiverges c D x w,
    ⟨h, w, hm, j, l, hv⟩, ?_⟩
  rintro x v ⟨h, w, hm, j, l, hv⟩
  rcases hv.unfold with ho | ⟨B, x', u, he, hb, hv'⟩
  · exact Or.inl ((hc x h hm).div j l ho)
  obtain ⟨p, t, ju, jt, _, _, _, he', eq⟩ := move hW (hc x h hm) j l
    ⟨_, _, _, he, rfl⟩ (hb.mono_right hg)
  obtain ⟨C, z, t', hz, eq', hf⟩ := he'.exists_rep_disjoint hE D
  obtain ⟨π, hp, hfix, _⟩ := Res.exists_perm_of_mk_eq (eq.trans eq') D hb hf
  have hx : Sum.inr (π • x') = z := congrArg Prod.fst hp
  have hvv : π • t = t' := congrArg Prod.snd hp
  subst z t'
  have eg : π • g = g := supp_supports g π fun a ha => hfix a (hg (Finset.mem_union_left _ ha))
  have ek : π • k = k := supp_supports k π fun a ha => hfix a (hg (Finset.mem_union_right _ ha))
  have ju' := NomSepAlg.join_smul π ju
  have jt' := NomSepAlg.join_smul π jt
  rw [eg] at ju'
  rw [ek] at jt'
  obtain ⟨p', hj', hp'⟩ := (ht x).exits hQI hm l hz (hf.mono_right hq)
  rw [join_cancel hj' jt'] at hp'
  exact Or.inr ⟨C, π • x', π • t, hz, hf, π • p, π • u, hp', ju', jt', hv'.smul hE hs hfix hd⟩

end Rounds

/-- Locality of iteration. The invariant need only be preserved on
back edges. There is no variant or termination premise. -/
theorem Proofs.local_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)} {I : Set (X × W)} {sc sQ sQI : Finset 𝔸}
    (hs : FunSupports (↑sc : Set 𝔸) c) (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (ht : ∀ x, M.Triple (c x) {p | (x, p) ∈ I} (sumPost Q I))
    (hc : ∀ x, Local M (c x) {p | (x, p) ∈ I}) (x : X) :
    Local M (Tree.dagger c x) {p | (x, p) ∈ I} := by
  intro h hh
  refine ⟨fun j => (Triple.dagger hE hs hQ hQI ht x h hh _ _ j).1, ?_, ?_⟩
  · rintro g w k v o j l ⟨_, _, _, he, rfl⟩
    let D := supp g ∪ supp k ∪ sQI ∪ (sc ∪ supp x)
    have hg : supp g ∪ supp k ⊆ D := Finset.subset_union_left.trans Finset.subset_union_left
    obtain ⟨B, y, u, hr, eq⟩ := he.rounds hE hs (D := D) Finset.subset_union_right
    obtain ⟨hf, p, t, ju, jt, he'⟩ := rounds_exit hE hI hW hs hQI ht hc hg
      (by intro a; simp only [D, Finset.mem_union]; tauto)
      (Finset.subset_union_left.trans Finset.subset_union_right) hr x h v rfl hh j l
    exact ⟨B, y, p, u, t, eq, hf.mono_right hg, ju, jt, he'⟩
  · intro g w k v j l hv
    let D := supp g ∪ supp k ∪ sQI ∪ sc
    have hd : sc ⊆ D := Finset.subset_union_right
    have hg : supp g ∪ supp k ⊆ D := Finset.subset_union_left.trans Finset.subset_union_left
    exact (rounds_div hE hW hs hQI ht hc hg (by intro a; simp only [D, Finset.mem_union]; tauto)
      hd hh j l (hv.rounds hE hs D)).diverges hE hs hd

end SSA.LocalOutcomes
