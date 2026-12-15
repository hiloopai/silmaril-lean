module

public import Silmaril.SSA.Krishnaswami.Seg.SegMarks.Thms
public import Silmaril.SSA.Krishnaswami.Seg.Trees.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegIn.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {Y : Type*} [Nominal 𝔸 Y]
  {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

omit [NomSepAlg 𝔸 W] in
theorem proof_segKnown_smul [NomSepAlg 𝔸 W] {π : FinPerm 𝔸} (hπ : ∀ a ∈ G, π a = a) (c : FsTree 𝔸 S X)
    (p : W × E.FsQ) : segKnown G (π • c) (π • p) = (segKnown G c p).map π.toEmbedding := by
  unfold segKnown
  rw [Finset.map_union, Finset.map_union, Finset.map_union, map_supp, map_supp, map_supp,
    FinPerm.map_eq_of_fixes hπ]
  rfl

theorem proof_supp_apply_subset {s : Finset 𝔸} {f : Y → FsTree 𝔸 S X}
    (hf : FunSupports (↑s : Set 𝔸) fun y => (f y).1) (y : Y) : supp (f y) ⊆ s ∪ supp y :=
  supp_subset fun π hπ => Subtype.ext (hf.apply y π hπ)

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_apply_smul {s : Finset 𝔸} {f : Y → FsTree 𝔸 S X}
    (hf : FunSupports (↑s : Set 𝔸) fun y => (f y).1) {π : FinPerm 𝔸} (hπ : ∀ a ∈ s, π a = a)
    (y : Y) : f (π • y) = π • f y :=
  Subtype.ext (hf π (fun a ha => hπ a (Finset.mem_coe.1 ha)) y).symm

theorem proof_nsupp_segFam (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) {s : Finset 𝔸} {f : Y → FsTree 𝔸 S X}
    (hf : FunSupports (↑s : Set 𝔸) fun y => (f y).1) :
    Seg.NSupp (G ∪ s) fun y p => M.segFam E G (f y) p := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro π hπ y p m o ho
    have hπG : ∀ a ∈ G, π a = a := fun a ha => hπ a (Finset.mem_union_left _ ha)
    have hfy := proof_apply_smul hf (fun a ha => hπ a (Finset.mem_union_right _ ha)) y
    obtain ⟨B, N, x, h', q', e, rfl⟩ := ho
    have e' := e.smul hE hN.marks hπG
    refine ⟨B.map π.toEmbedding, N.map π.toEmbedding, π • x, π • h', π • q', ?_, ?_⟩
    · rw [hfy, proof_segKnown_smul hπG]
      exact e'
    · rw [← Finset.map_union]
      rfl
  · intro π hπ y p d hd
    have hπG : ∀ a ∈ G, π a = a := fun a ha => hπ a (Finset.mem_union_left _ ha)
    have hfy := proof_apply_smul hf (fun a ha => hπ a (Finset.mem_union_right _ ha)) y
    obtain ⟨B, N, c', h', q', r, hd⟩ := hd
    have r' := r.smul hE hN hπG
    refine ⟨B.map π.toEmbedding, N.map π.toEmbedding, π • c', π • h', π • q', ?_, ?_⟩
    · rw [hfy, proof_segKnown_smul hπG]
      exact r'
    · rcases hd with rfl | ⟨hd, rfl⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨?_, rfl⟩
        have hd' := hd.smul hE hN hπG
        rw [hfy, proof_segKnown_smul hπG, ← Finset.map_union, ← Finset.map_union]
        exact hd'
  · intro π hπ y p hi
    have hπG : ∀ a ∈ G, π a = a := fun a ha => hπ a (Finset.mem_union_left _ ha)
    have hfy := proof_apply_smul hf (fun a ha => hπ a (Finset.mem_union_right _ ha)) y
    have hi' := AInfs.smul hE hN hπG hi
    show M.AInfs E (segKnown G (f (π • y)) (π • p)) (f (π • y)).1 (π • p).1 (π • p).2.1
    rw [hfy, proof_segKnown_smul hπG]
    exact hi'
  · intro y p m o ho
    obtain ⟨h₀, q₀⟩ := p
    obtain ⟨B, N, x, h', q', e, rfl, hdis, hx, hh, hq⟩ :=
      segFam_ex_run hE hI hW hN (f y) (h₀, q₀) subset_rfl ho
    have hfy := proof_supp_apply_subset hf y
    rw [Res.supp_mk, supp_prod, supp_prod]
    intro a ha
    have h1 := @hx a
    have h2 := @hh a
    have h3 := @hq a
    have h4 := @hfy a
    simp only [segKnown, supp_prod, Finset.mem_sdiff, Finset.mem_union] at ha h1 h2 h3 h4 ⊢
    grind
  · intro y p d hd
    obtain ⟨h₀, q₀⟩ := p
    obtain ⟨B, N, c', h', q', r, hd⟩ := hd
    have hq : supp q' ⊆ G ∪ supp q₀ ∪ N := Env.FsQ.supp_subset
      (r.state_supports (hN.mono Finset.subset_union_left) (supports_of_segKnown (h₀, q₀)))
    have key : ∀ z : E.FsQ ⊕ E.FsQ, supp (𝔸 := 𝔸) z ⊆ supp q' →
        supp (Res.mk N z) ⊆ G ∪ s ∪ (supp y ∪ supp (h₀, q₀)) := by
      intro z hz a ha
      rw [Res.supp_mk] at ha
      have h3 := hq (hz (Finset.mem_sdiff.1 ha).1)
      have h4 := (Finset.mem_sdiff.1 ha).2
      simp only [supp_prod, Finset.mem_union] at h3 ⊢
      tauto
    rcases hd with rfl | ⟨-, rfl⟩
    · exact key _ (by rw [Seg.supp_inl])
    · exact key _ (by rw [Seg.supp_inr])

theorem proof_inSeg_segFam (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) : Seg.InSeg (E.nenv hN).div (M.segFam E G c) where
  supp := ⟨G ∪ supp c, proof_nsupp_segFam hE hI hW hN (f := fun _ : Seg.Pt.{0} => c)
    fun π hπ _ => congrArg Subtype.val (supp_supports c π hπ)⟩
  kept p mk o ho hm := by
    obtain ⟨B, N, x, h', q', e, rfl, hdis, -, -, -⟩ :=
      segFam_ex_run hE hI hW hN c p subset_rfl ho
    obtain ⟨rfl, hq⟩ := e.marks_not_moved hm
    obtain rfl : q' = p.2 := Subtype.ext hq
    show Res.mk (B ∪ ∅) (Sum.inr p.2 : E.FsQ ⊕ E.FsQ) = Res.mk ∅ (Sum.inr p.2)
    refine Seg.mk_union_of_disjoint ∅ ?_
    rw [Seg.supp_inr]
    refine (Finset.disjoint_union_left.1 hdis).1.mono_right fun a ha => ?_
    simp [segKnown, ha]

end Machine

end SSA
