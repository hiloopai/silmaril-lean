module

public import Silmaril.SSA.Krishnaswami.Seg.SegRet.Thms
public import Silmaril.SSA.Krishnaswami.Par.AlongSeq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegBind.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

theorem proof_segKnown_next {sd : Finset 𝔸} {d : X → FsTree 𝔸 S Y}
    (hd : FunSupports (↑sd : Set 𝔸) fun x => (d x).1) {D B N : Finset 𝔸} {x : X} {h₁ : W}
    {q₁ : E.FsQ} {q : E.FsQ} (hG : G ∪ supp q ⊆ D) (hsd : sd ⊆ D) (hx : supp x ⊆ D ∪ B ∪ N)
    (hh : supp h₁ ⊆ D ∪ B ∪ N) (hq : supp q₁ ⊆ G ∪ supp q ∪ N) :
    segKnown G (d x) (h₁, q₁) ⊆ D ∪ B ∪ N := by
  intro a ha
  have h1 := @supp_apply_subset _ _ _ _ _ _ _ _ _ _ _ _ hd x a
  have h2 := @hG a
  have h3 := @hsd a
  have h4 := @hx a
  have h5 := @hh a
  have h6 := @hq a
  simp only [segKnown, Finset.mem_union] at ha h1 h2 h3 h4 h5 h6 ⊢
  grind

theorem proof_ext_segFam (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) {sd : Finset 𝔸} {d : X → FsTree 𝔸 S Y}
    (hd : FunSupports (↑sd : Set 𝔸) fun x => (d x).1) {C D : Finset 𝔸} (hC : Disjoint C D)
    (hG : G ⊆ D) (hsd : sd ⊆ D) (x : X) (p : W × E.FsQ) :
    Seg.ext (fun x p => M.segFam E G (d x) p) (Res.mk C (x, p)) =
      Seg.nuO C (M.segFam E G (d x) p) :=
  Seg.ext_mk (nsupp_segFam hE hI hW hN hd) (hC.mono_right (Finset.union_subset hG hsd)) x p

omit [NomSepAlg 𝔸 W] in
theorem proof_disjoint_supp_state {D B N N₂ : Finset 𝔸} {q q' : E.FsQ} (hG : G ∪ supp q ⊆ D)
    (hB : Disjoint B (D ∪ N)) (hN₂ : Disjoint N₂ B) (hq : supp q' ⊆ G ∪ supp q ∪ (N ∪ N₂))
    (z : E.FsQ ⊕ E.FsQ) (hz : supp (𝔸 := 𝔸) z = supp q') : Disjoint B (supp z) := by
  rw [hz, Finset.disjoint_left]
  intro a ha ha'
  have h1 := Finset.disjoint_left.1 hB ha
  have h2 := Finset.disjoint_right.1 hN₂ ha
  have h3 := hq ha'
  have h4 := @hG a
  simp only [Finset.mem_union] at h1 h3 h4
  grind

theorem proof_segFam_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) {sd : Finset 𝔸} {d : X → FsTree 𝔸 S Y}
    (hd : FunSupports (↑sd : Set 𝔸) fun x => (d x).1) (p : W × E.FsQ) :
    M.segFam E G (FsTree.bind c d) p =
      Seg.nbind (M.segFam E G c) (fun x p => M.segFam E G (d x) p) p := by
  obtain ⟨h, q⟩ := p
  have hb : (FsTree.bind c d).1 = Tree.bind c.1 fun x => (d x).1 := FsTree.bind_val c ⟨sd, hd⟩
  -- the names known: those of the two trees, of `d`, of the part and of the state
  obtain ⟨D, hD⟩ : ∃ D : Finset 𝔸,
      D = segKnown G (FsTree.bind c d) (h, q) ∪ segKnown G c (h, q) ∪ sd := ⟨_, rfl⟩
  have hDb : segKnown G (FsTree.bind c d) (h, q) ⊆ D := by
    rw [hD]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have hDc : segKnown G c (h, q) ⊆ D := by
    rw [hD]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  have hsd : sd ⊆ D := by
    rw [hD]
    exact Finset.subset_union_right
  have hG : G ⊆ D := fun a ha => hDc (by simp [segKnown, ha])
  have hGq : G ∪ supp q ⊆ D := fun a ha => hDc (by
    simp only [segKnown, Finset.mem_union] at ha ⊢
    tauto)
  clear hD
  have km := aKnown_marks hN c (h, q) hDc
  have kp := aKnown_plain hN c (h, q) hDc
  refine Seg.Obs.ext' (fun m o => ?_) (fun dd => ?_) ?_
  · constructor
    · intro ho
      obtain ⟨B, N, y, h₂, q₂, e, rfl, -, -, -, -⟩ :=
        segFam_ex_run hE hI hW hN (FsTree.bind c d) (h, q) hDb ho
      rw [hb] at e
      obtain ⟨B₁, N₁, x, h₁, ⟨q₁, m₁⟩, B₂, N₂, e₁, e₂, rfl, rfl⟩ := e.of_bind hI hW rfl km
      obtain ⟨q₁', rfl, ho₁, hdis, hx, hh, hq⟩ := segFam_ex_of hE hI hW hN c (h, q) hDc e₁
      obtain ⟨m₂, rfl, e₂'⟩ := e₂.marks_one
      have hK := proof_segKnown_next (G := G) hd hGq hsd hx hh hq
      refine ⟨m₁, _, m₂, ho₁, ?_, rfl⟩
      rw [proof_ext_segFam hE hI hW hN hd hdis hG hsd]
      refine ⟨Res.mk (B₂ ∪ N₂) (y, (h₂, q₂)),
        (segFam_ex_iff hE hI hW hN (d x) (h₁, q₁') hK m₂ _).2 ⟨B₂, N₂, y, h₂, q₂, e₂', rfl⟩, ?_⟩
      rw [Res.nu_mk]
      exact congrArg (fun C => Res.mk C (y, (h₂, q₂))) (by grind)
    · rintro ⟨m₁, o₁, m₂, ho₁, ho₂, rfl⟩
      obtain ⟨B₁, N₁, x, h₁, q₁, e₁, rfl, hdis, hx, hh, hq⟩ :=
        segFam_ex_run hE hI hW hN c (h, q) hDc ho₁
      have hK := proof_segKnown_next (G := G) hd hGq hsd hx hh hq
      rw [proof_ext_segFam hE hI hW hN hd hdis hG hsd] at ho₂
      obtain ⟨o₂, ho₂, rfl⟩ := ho₂
      obtain ⟨B₂, N₂, y, h₂, q₂, e₂, rfl, -, -, -, -⟩ :=
        segFam_ex_run hE hI hW hN (d x) (h₁, q₁) hK ho₂
      have e := AExits.bind hd e₁ hsd (e₂.marks_from m₁)
      rw [← hb] at e
      refine (segFam_ex_iff hE hI hW hN (FsTree.bind c d) (h, q) hDb _ _).2
        ⟨_, _, y, h₂, q₂, e, ?_⟩
      rw [Res.nu_mk]
      exact congrArg (fun C => Res.mk C (y, (h₂, q₂))) (by grind)
  · constructor
    · intro hdd
      obtain ⟨B, N, t', h', q', r, hdd⟩ :=
        (segFam_dead_iff hE hI hW hN (FsTree.bind c d) (h, q) hDb dd).1 hdd
      rw [hb] at r
      rcases r.of_bind hI hW rfl kp with
        ⟨c', r₁, rfl⟩ | ⟨B₁, N₁, x, h₁, q₁, B₂, N₂, e₁, r₂, rfl, rfl⟩
      · rcases hdd with rfl | ⟨hdiv, rfl⟩
        · exact Or.inl ((segFam_dead_iff hE hI hW hN c (h, q) hDc _).2
            ⟨B, N, c', h', q', r₁, Or.inl rfl⟩)
        · rcases ADiv.of_bind hI hW (r₁.known hI hW kp) hdiv with hdiv₁ | ⟨B₁, x, h₁, es, hdiv₂⟩
          · exact Or.inl ((segFam_dead_iff hE hI hW hN c (h, q) hDc _).2
              ⟨B, N, c', h', q', r₁, Or.inr ⟨hdiv₁, rfl⟩⟩)
          · have e₁ := (r₁.trans es.of_still.runs).exits rfl
            obtain ⟨m₁, hm₁⟩ := e₁.to_marks
            have e₁' := hm₁ 1
            obtain ⟨q₁', hq₁', ho₁, hdis, hx, hh, hq⟩ :=
              segFam_ex_of hE hI hW hN c (h, q) hDc e₁'
            obtain rfl : q₁' = q' := Subtype.ext hq₁'
            have hK := proof_segKnown_next (G := G) hd hGq hsd hx hh hq
            refine Or.inr ⟨_, _, ho₁, ?_⟩
            rw [proof_ext_segFam hE hI hW hN hd hdis hG hsd]
            refine ⟨Res.mk ∅ (Sum.inr q₁'),
              (segFam_dead_iff hE hI hW hN (d x) (h₁, q₁') hK _).2
                ⟨∅, ∅, _, h₁, q₁', ARuns.refl _ _ _ _, Or.inr ⟨hdiv₂.anti ?_, rfl⟩⟩, ?_⟩
            · intro a ha
              simp only [Finset.mem_union, Finset.notMem_empty, or_false] at ha ⊢
              tauto
            · rw [Res.nu_mk]
              have hz : Disjoint (B ∪ B₁) (supp (𝔸 := 𝔸) (Sum.inr q₁' : E.FsQ ⊕ E.FsQ)) :=
                proof_disjoint_supp_state (N₂ := ∅) hGq
                  (by have := e₁.disjoint; rwa [Finset.union_empty] at this)
                  (Finset.disjoint_empty_left _) (by rw [Finset.union_empty] at hq ⊢; exact hq) _
                  (Seg.supp_inr _)
              have e : B ∪ B₁ ∪ (N ∪ ∅) ∪ ∅ = B ∪ B₁ ∪ N := by simp
              rw [e]
              exact Seg.mk_union_of_disjoint N hz
      · obtain ⟨m₁, hm₁⟩ := e₁.to_marks
        have e₁' := hm₁ 1
        obtain ⟨q₁', hq₁', ho₁, hdis, hx, hh, hq⟩ := segFam_ex_of hE hI hW hN c (h, q) hDc e₁'
        obtain rfl : q₁'.1 = q₁ := hq₁'
        have hK := proof_segKnown_next (G := G) hd hGq hsd hx hh hq
        have hq' : supp q' ⊆ G ∪ supp q ∪ (N₁ ∪ N₂) := by
          have h1 : supp q' ⊆ G ∪ supp q₁' ∪ N₂ := Env.FsQ.supp_subset
            (r₂.state_supports (hN.mono Finset.subset_union_left)
              (supports_of_segKnown (h₁, q₁')))
          intro a ha
          have h2 := h1 ha
          have h3 := @hq a
          simp only [Finset.mem_union] at h2 h3 ⊢
          tauto
        have hcl : ∀ z : E.FsQ ⊕ E.FsQ, supp (𝔸 := 𝔸) z = supp q' →
            Res.nu (B₁ ∪ N₁) (Res.mk N₂ z) = Res.mk (N₁ ∪ N₂) z := by
          intro z hz
          rw [Res.nu_mk, Finset.union_assoc]
          exact Seg.mk_union_of_disjoint _ (proof_disjoint_supp_state hGq e₁.disjoint
            (r₂.names_disjoint.mono_right fun a ha => by simp [ha]) hq' z hz)
        refine Or.inr ⟨_, _, ho₁, ?_⟩
        rw [proof_ext_segFam hE hI hW hN hd hdis hG hsd]
        rcases hdd with rfl | ⟨hdiv, rfl⟩
        · exact ⟨Res.mk N₂ (Sum.inl q'), (segFam_dead_iff hE hI hW hN (d x) (h₁, q₁') hK _).2
            ⟨B₂, N₂, t', h', q', r₂, Or.inl rfl⟩, hcl _ (Seg.supp_inl _)⟩
        · refine ⟨Res.mk N₂ (Sum.inr q'), (segFam_dead_iff hE hI hW hN (d x) (h₁, q₁') hK _).2
            ⟨B₂, N₂, t', h', q', r₂, Or.inr ⟨hdiv.anti ?_, rfl⟩⟩, hcl _ (Seg.supp_inr _)⟩
          intro a ha
          simp only [Finset.mem_union] at ha ⊢
          tauto
    · rintro (hdd | ⟨m₁, o₁, ho₁, hdd⟩)
      · obtain ⟨B, N, c', h', q', r, hdd⟩ :=
          (segFam_dead_iff hE hI hW hN c (h, q) hDc dd).1 hdd
        have r' := r.bind_left hd hsd
        rw [← hb] at r'
        refine (segFam_dead_iff hE hI hW hN (FsTree.bind c d) (h, q) hDb dd).2
          ⟨B, N, _, h', q', r', ?_⟩
        rcases hdd with rfl | ⟨hdiv, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨ADiv.bind_left hd (hsd.trans (Finset.subset_union_left.trans
            Finset.subset_union_left)) hdiv, rfl⟩
      · obtain ⟨B₁, N₁, x, h₁, q₁, e₁, rfl, hdis, hx, hh, hq⟩ :=
          segFam_ex_run hE hI hW hN c (h, q) hDc ho₁
        have hK := proof_segKnown_next (G := G) hd hGq hsd hx hh hq
        rw [proof_ext_segFam hE hI hW hN hd hdis hG hsd] at hdd
        obtain ⟨d₀, hd₀, rfl⟩ := hdd
        obtain ⟨B₂, N₂, t', h', q', r₂, hd₀⟩ :=
          (segFam_dead_iff hE hI hW hN (d x) (h₁, q₁) hK d₀).1 hd₀
        have r := e₁.of_marks.bind_runs hd hsd r₂
        have hq' : supp q' ⊆ G ∪ supp q ∪ (N₁ ∪ N₂) := Env.FsQ.supp_subset
          ((r.state_supports (hN.mono Finset.subset_union_left) (supports_of_segKnown (h, q))))
        have hcl : ∀ z : E.FsQ ⊕ E.FsQ, supp (𝔸 := 𝔸) z = supp q' →
            Res.nu (B₁ ∪ N₁) (Res.mk N₂ z) = Res.mk (N₁ ∪ N₂) z := by
          intro z hz
          rw [Res.nu_mk, Finset.union_assoc]
          exact Seg.mk_union_of_disjoint _ (proof_disjoint_supp_state hGq e₁.of_marks.disjoint
            (r₂.names_disjoint.mono_right fun a ha => by simp [ha]) hq' z hz)
        rw [← hb] at r
        refine (segFam_dead_iff hE hI hW hN (FsTree.bind c d) (h, q) hDb _).2
          ⟨_, _, t', h', q', r, ?_⟩
        rcases hd₀ with rfl | ⟨hdiv, rfl⟩
        · exact Or.inl (hcl _ (Seg.supp_inl _))
        · refine Or.inr ⟨hdiv.anti ?_, hcl _ (Seg.supp_inr _)⟩
          intro a ha
          simp only [Finset.mem_union] at ha ⊢
          tauto
  · constructor
    · intro hi
      have hi' := (segFam_inf_iff hE hI hW hN (FsTree.bind c d) (h, q) hDb).1 hi
      rw [hb] at hi'
      rcases AInfs.of_bind hI hW kp hi' with hi₁ | ⟨B₁, N₁, x, h₁, q₁, e₁, hi₂⟩
      · exact Or.inl ((segFam_inf_iff hE hI hW hN c (h, q) hDc).2 hi₁)
      · obtain ⟨m₁, hm₁⟩ := e₁.to_marks
        have e₁' := hm₁ 1
        obtain ⟨q₁', hq₁', ho₁, hdis, hx, hh, hq⟩ := segFam_ex_of hE hI hW hN c (h, q) hDc e₁'
        obtain rfl : q₁'.1 = q₁ := hq₁'
        have hK := proof_segKnown_next (G := G) hd hGq hsd hx hh hq
        refine Or.inr ⟨_, _, ho₁, ?_⟩
        rw [proof_ext_segFam hE hI hW hN hd hdis hG hsd]
        exact (segFam_inf_iff hE hI hW hN (d x) (h₁, q₁') hK).2 hi₂
    · rintro (hi | ⟨m₁, o₁, ho₁, hi⟩)
      · have hi' := AInfs.bind_left hd hsd ((segFam_inf_iff hE hI hW hN c (h, q) hDc).1 hi)
        rw [← hb] at hi'
        exact (segFam_inf_iff hE hI hW hN (FsTree.bind c d) (h, q) hDb).2 hi'
      · obtain ⟨B₁, N₁, x, h₁, q₁, e₁, rfl, hdis, hx, hh, hq⟩ :=
          segFam_ex_run hE hI hW hN c (h, q) hDc ho₁
        have hK := proof_segKnown_next (G := G) hd hGq hsd hx hh hq
        rw [proof_ext_segFam hE hI hW hN hd hdis hG hsd] at hi
        have hi₂ := (segFam_inf_iff hE hI hW hN (d x) (h₁, q₁) hK).1 hi
        have hi' := (e₁.of_marks.bind_ret hd hsd).infs hi₂
        rw [← hb] at hi'
        exact (segFam_inf_iff hE hI hW hN (FsTree.bind c d) (h, q) hDb).2 hi'

theorem proof_segEl_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) {d : X → FsTree 𝔸 S Y} (hd : FsTree.Adm d) :
    segEl hE hI hW hN (FsTree.bind c d) =
      Seg.NSeg.bind (segEl hE hI hW hN c) fun x => segEl hE hI hW hN (d x) := by
  refine Subtype.ext ?_
  rw [Seg.NSeg.bind_val _ (adm_segEl hE hI hW hN hd)]
  obtain ⟨sd, hsd⟩ := hd
  exact funext fun p => proof_segFam_bind hE hI hW hN c hsd p

end Machine

end SSA
