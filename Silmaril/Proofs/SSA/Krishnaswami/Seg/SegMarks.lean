module

public import Silmaril.SSA.Krishnaswami.Seg.SegMarks.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegMarks.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Seg

variable {A : Type*} [Nominal 𝔸 A]

theorem proof_mk_union_of_disjoint {B : Finset 𝔸} (C : Finset 𝔸) {x : A} (h : Disjoint B (supp x)) :
    Res.mk (B ∪ C) x = Res.mk C x :=
  Res.mk_congr fun a ha => by
    have := Finset.disjoint_right.1 h ha
    simp only [Finset.mem_union]
    tauto

end Seg

namespace Machine

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

section Marks

variable {E : Env 𝔸 W}

theorem AExits.proof_of_marks {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {s s' : E.marks.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E.marks D c h s B N x h' s') :
    M.AExits E D c h (s : E.Q × Seg.Mark).1 B N x h' (s' : E.Q × Seg.Mark).1 := by
  induction e with
  | ret D x h q => exact AExits.ret D x h _
  | step hj hs hj' hd _ ih => exact AExits.step (E := E) hj hs hj' hd ih
  | move hm hj hd hdh _ ih => exact AExits.move (E := E) hm.1 hj hd hdh ih

theorem ARuns.proof_of_marks {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {s s' : E.marks.Q}
    {B N : Finset 𝔸} (r : M.ARuns E.marks D c h s B N c' h' s') :
    M.ARuns E D c h (s : E.Q × Seg.Mark).1 B N c' h' (s' : E.Q × Seg.Mark).1 := by
  induction r with
  | refl D c h q => exact ARuns.refl D c h _
  | step hj hs hj' hd _ ih => exact ARuns.step (E := E) hj hs hj' hd ih
  | move hm hj hd hdh _ ih => exact ARuns.move (E := E) hm.1 hj hd hdh ih

theorem AExits.proof_marks_shift {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {s s' : E.marks.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E.marks D c h s B N x h' s') :
    ∃ m : Seg.Mark, (s' : E.Q × Seg.Mark).2 = (s : E.Q × Seg.Mark).2 * m ∧
      (m.moved = false → N = ∅ ∧ (s' : E.Q × Seg.Mark).1 = (s : E.Q × Seg.Mark).1) ∧
      ∀ m₁ : Seg.Mark, M.AExits E.marks D c h (E.withMarks (s : E.Q × Seg.Mark).1 m₁) B N x h'
        (E.withMarks (s' : E.Q × Seg.Mark).1 (m₁ * m)) := by
  induction e with
  | ret D x h q =>
    refine ⟨1, (mul_one _).symm, fun _ => ⟨rfl, rfl⟩, fun m₁ => ?_⟩
    rw [mul_one]
    exact AExits.ret D x h _
  | step hj hs hj' hd _ ih =>
    obtain ⟨m, h1, h2, h3⟩ := ih
    exact ⟨m, h1, h2, fun m₁ => AExits.step (E := E.marks) hj hs hj' hd (h3 m₁)⟩
  | @move D c h w h'' q q' q'' B N N' x acc hm hj hd hdh _ ih =>
    obtain ⟨m, h1, -, h3⟩ := ih
    refine ⟨⟨true, acc⟩ * m, ?_, fun hmv => ?_, fun m₁ => ?_⟩
    · rw [h1, hm.2, mul_assoc]
    · simp at hmv
    · have := h3 (m₁ * ⟨true, acc⟩)
      rw [mul_assoc] at this
      exact AExits.move (E := E.marks)
        (q' := E.withMarks (q' : E.Q × Seg.Mark).1 (m₁ * ⟨true, acc⟩)) ⟨hm.1, rfl⟩ hj hd hdh this

theorem AExits.proof_to_marks {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E D c h q B N x h' q') :
    ∃ m : Seg.Mark, ∀ m₁ : Seg.Mark,
      M.AExits E.marks D c h (E.withMarks q m₁) B N x h' (E.withMarks q' (m₁ * m)) := by
  induction e with
  | ret D x h q =>
    refine ⟨1, fun m₁ => ?_⟩
    rw [mul_one]
    exact AExits.ret D x h _
  | step hj hs hj' hd _ ih =>
    obtain ⟨m, h3⟩ := ih
    exact ⟨m, fun m₁ => AExits.step (E := E.marks) hj hs hj' hd (h3 m₁)⟩
  | @move D c h w h'' q q' q'' B N N' x acc hm hj hd hdh _ ih =>
    obtain ⟨m, h3⟩ := ih
    refine ⟨⟨true, acc⟩ * m, fun m₁ => ?_⟩
    have := h3 (m₁ * ⟨true, acc⟩)
    rw [mul_assoc] at this
    exact AExits.move (E := E.marks) (q' := E.withMarks q' (m₁ * ⟨true, acc⟩)) ⟨hm, rfl⟩ hj hd hdh
      this

theorem AExits.proof_marks_one {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} {x : X} {m₁ m' : Seg.Mark}
    (e : M.AExits E.marks D c h (E.withMarks q m₁) B N x h' (E.withMarks q' m')) :
    ∃ m : Seg.Mark, m' = m₁ * m ∧
      M.AExits E.marks D c h (E.withMarks q 1) B N x h' (E.withMarks q' m) := by
  obtain ⟨m, h1, -, h3⟩ := e.proof_marks_shift
  refine ⟨m, h1, ?_⟩
  have := h3 1
  rwa [one_mul] at this

theorem AExits.proof_still_marks {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q' : E.still.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E.still D c h q B N x h' q') (m : Seg.Mark) :
    M.AExits E.marks D c h (E.withMarks q m) B N x h' (E.withMarks q' m) := by
  induction e with
  | ret D x h q => exact AExits.ret D x h _
  | step hj hs hj' hd _ ih => exact AExits.step (E := E.marks) hj hs hj' hd ih
  | move hm => exact hm.elim

theorem AExits.proof_marks_still {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {s s' : E.marks.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E.marks D c h s B N x h' s') :
    (s : E.Q × Seg.Mark).2.moved = false → (s' : E.Q × Seg.Mark).2.moved = false →
      M.AExits E.still D c h (s : E.Q × Seg.Mark).1 B N x h' (s' : E.Q × Seg.Mark).1 := by
  induction e with
  | ret D x h q => exact fun _ _ => AExits.ret (E := E.still) D x h _
  | step hj hs hj' hd _ ih =>
    exact fun h1 h2 => AExits.step (E := E.still) hj hs hj' hd (ih h1 h2)
  | @move D c h w h'' q q' q'' B N N' x acc hm hj hd hdh e _ =>
    intro _ h2
    obtain ⟨m, h1, -, -⟩ := e.proof_marks_shift
    rw [h1, hm.2] at h2
    simp at h2

end Marks

section Named

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

theorem ARuns.proof_state_supports {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q'' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q'') :
    ∀ {G : Finset 𝔸}, E.Named G → Supports (↑G : Set 𝔸) q →
      Supports (↑(G ∪ N) : Set 𝔸) q'' := by
  induction r with
  | refl D c h q =>
    intro G _ hq
    rwa [Finset.union_empty]
  | step _ _ _ _ _ ih => exact fun hN hq => ih hN hq
  | @move D c c'' h w h'' q q' q'' B N N' acc hm _ _ _ _ ih =>
    intro G hN hq
    have := ih (hN.mono Finset.subset_union_left) (hN.made G q N acc q' subset_rfl hq hm)
    rwa [Finset.union_assoc] at this

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] in
@[local simp] theorem _root_.SSA.Env.FsQ.proof_of_val (q : E.Q) {t : Finset 𝔸}
    (h : Supports (↑t : Set 𝔸) q) : (Env.FsQ.of q h).1 = q := rfl

omit [NomSepAlg 𝔸 W] in
theorem _root_.SSA.Env.FsQ.proof_supp_of_subset (q : E.Q) {t : Finset 𝔸}
    (h : Supports (↑t : Set 𝔸) q) : supp (Env.FsQ.of q h) ⊆ t :=
  Env.FsQ.supp_subset h

omit [NomSepAlg 𝔸 W] in
theorem proof_supports_of_segKnown (p : W × E.FsQ) :
    Supports (↑(G ∪ supp p.2) : Set 𝔸) p.2.1 := fun π hπ =>
  p.2.supports π fun a ha => hπ a (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 ha)))

theorem proof_aKnown_plain (hN : E.Named G) (c : FsTree 𝔸 S X) (p : W × E.FsQ) {D : Finset 𝔸}
    (hD : segKnown G c p ⊆ D) : AKnown E D c.1 p.1 p.2.1 where
  env := hN.mono fun a ha => hD (by simp [segKnown, ha])
  tree := fun π hπ => congrArg Subtype.val (supp_supports c π fun a ha =>
    hπ a (Finset.mem_coe.2 (hD (by simp [segKnown, Finset.mem_coe.1 ha]))))
  part := fun a ha => hD (by simp [segKnown, ha])
  state := fun π hπ => p.2.supports π fun a ha =>
    hπ a (Finset.mem_coe.2 (hD (by simp [segKnown, Finset.mem_coe.1 ha])))

theorem proof_segFam_ex_of (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) (p : W × E.FsQ) {D : Finset 𝔸}
    (hD : segKnown G c p ⊆ D) {B N : Finset 𝔸} {x : X} {h' : W} {q' : E.Q} {m : Seg.Mark}
    (e : M.AExits E.marks D c.1 p.1 (E.withMarks p.2.1 1) B N x h' (E.withMarks q' m)) :
    ∃ q₀ : E.FsQ, q₀.1 = q' ∧ (m, Res.mk (B ∪ N) (x, (h', q₀))) ∈ (M.segFam E G c p).ex ∧
      Disjoint (B ∪ N) D ∧ supp x ⊆ D ∪ B ∪ N ∧ supp h' ⊆ D ∪ B ∪ N ∧
      supp q₀ ⊆ G ∪ supp p.2 ∪ N := by
  have k := aKnown_marks hN c p hD
  have kx := e.known hI hW k
  have hq : Supports (↑(G ∪ supp p.2 ∪ N) : Set 𝔸) q' :=
    (Env.supports_marks m).1 (e.state_supports (hN.marks.mono Finset.subset_union_left)
      ((Env.supports_marks 1).2 (proof_supports_of_segKnown p)))
  refine ⟨Env.FsQ.of q' hq, rfl,
    (segFam_ex_iff hE hI hW hN c p hD m _).2 ⟨B, N, x, h', _, e, rfl⟩, ?_, kx.supp_ret, kx.part,
    Env.FsQ.proof_supp_of_subset q' hq⟩
  exact Finset.disjoint_union_left.2 ⟨e.disjoint.mono_right Finset.subset_union_left,
    e.names_disjoint⟩

theorem proof_segFam_ex_run (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) (p : W × E.FsQ) {D : Finset 𝔸}
    (hD : segKnown G c p ⊆ D) {m : Seg.Mark} {o : Res 𝔸 (X × (W × E.FsQ))}
    (ho : (m, o) ∈ (M.segFam E G c p).ex) :
    ∃ (B N : Finset 𝔸) (x : X) (h' : W) (q' : E.FsQ),
      M.AExits E.marks D c.1 p.1 (E.withMarks p.2.1 1) B N x h' (E.withMarks q'.1 m) ∧
      o = Res.mk (B ∪ N) (x, (h', q')) ∧ Disjoint (B ∪ N) D ∧
      supp x ⊆ D ∪ B ∪ N ∧ supp h' ⊆ D ∪ B ∪ N ∧ supp q' ⊆ G ∪ supp p.2 ∪ N := by
  obtain ⟨B, N, x, h', q', e, rfl⟩ := (segFam_ex_iff hE hI hW hN c p hD m o).1 ho
  have kx := e.known hI hW (aKnown_marks hN c p hD)
  have hq : Supports (↑(G ∪ supp p.2 ∪ N) : Set 𝔸) q'.1 :=
    (Env.supports_marks m).1 (e.state_supports (hN.marks.mono Finset.subset_union_left)
      ((Env.supports_marks 1).2 (proof_supports_of_segKnown p)))
  refine ⟨B, N, x, h', q', e, rfl, ?_, kx.supp_ret, kx.part, Env.FsQ.supp_subset hq⟩
  exact Finset.disjoint_union_left.2 ⟨e.disjoint.mono_right Finset.subset_union_left,
    e.names_disjoint⟩

theorem proof_segFam_dead_change (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) (p : W × E.FsQ) {D : Finset 𝔸} (D' : Finset 𝔸)
    (hD : segKnown G c p ⊆ D) (hD' : segKnown G c p ⊆ D') {B N : Finset 𝔸} {c' : Tree S.R X}
    {h' : W} {q' : E.FsQ} (r : M.ARuns E D c.1 p.1 p.2.1 B N c' h' q'.1) :
    ∃ (B' N' : Finset 𝔸) (c'' : Tree S.R X) (h'' : W) (q'' : E.FsQ),
      M.ARuns E D' c.1 p.1 p.2.1 B' N' c'' h'' q''.1 ∧
      Res.mk N' (Sum.inl q'' : E.FsQ ⊕ E.FsQ) = Res.mk N (Sum.inl q') ∧
      Res.mk N' (Sum.inr q'' : E.FsQ ⊕ E.FsQ) = Res.mk N (Sum.inr q') ∧
      (M.ADiv E (D ∪ B ∪ N) c' h' q'.1 → M.ADiv E (D' ∪ B' ∪ N') c'' h'' q''.1) := by
  have k₁ := proof_aKnown_plain hN c p (D := segKnown G c p) subset_rfl
  obtain ⟨π, hπ, r'⟩ := r.rename hE k₁ hD D'
  have hq : Supports (↑(G ∪ supp p.2 ∪ N) : Set 𝔸) q'.1 :=
    r.proof_state_supports (hN.mono Finset.subset_union_left) (proof_supports_of_segKnown p)
  have hfix : ∀ a ∈ supp q' \ N, π a = a := by
    intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
    have h3 := Env.FsQ.supp_subset hq h1
    refine hπ a ?_
    simp only [segKnown, Finset.mem_union] at h3 ⊢
    tauto
  have e1 : ∀ z : E.FsQ ⊕ E.FsQ, supp (𝔸 := 𝔸) z ⊆ supp q' →π • Res.mk N z = Res.mk N z := by
    intro z hz
    refine smul_eq_of_fixes_supp fun a ha => hfix a ?_
    rw [Res.supp_mk] at ha
    exact Finset.mem_sdiff.2 ⟨hz (Finset.mem_sdiff.1 ha).1, (Finset.mem_sdiff.1 ha).2⟩
  refine ⟨B.map π.toEmbedding, N.map π.toEmbedding, π • c', π • h', π • q', r', ?_, ?_, ?_⟩
  · exact e1 (Sum.inl q') (by rw [Seg.supp_inl])
  · exact e1 (Sum.inr q') (by rw [Seg.supp_inr])
  · intro hd
    have hd' := hd.smul hE k₁.env hπ
    refine ADiv.change hE hI hW (r'.known hI hW k₁) ?_ ?_ hd'
    · have := FinPerm.subset_map_of_fixes hπ hD
      simp only [Finset.map_union]
      intro a ha
      simp only [Finset.mem_union] at ha ⊢
      grind
    · intro a ha
      have := @hD' a
      simp only [Finset.mem_union] at ha this ⊢
      grind

theorem proof_segFam_dead_iff (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) (p : W × E.FsQ) {D : Finset 𝔸}
    (hD : segKnown G c p ⊆ D) (d : Res 𝔸 (E.FsQ ⊕ E.FsQ)) :
    d ∈ (M.segFam E G c p).dead ↔ ∃ (B N : Finset 𝔸) (c' : Tree S.R X) (h' : W) (q' : E.FsQ),
      M.ARuns E D c.1 p.1 p.2.1 B N c' h' q'.1 ∧
      (d = Res.mk N (Sum.inl q') ∨
        (M.ADiv E (D ∪ B ∪ N) c' h' q'.1 ∧ d = Res.mk N (Sum.inr q'))) := by
  constructor
  · rintro ⟨B, N, c', h', q', r, hd⟩
    obtain ⟨B', N', c'', h'', q'', r', e1, e2, hdiv⟩ :=
      proof_segFam_dead_change hE hI hW hN c p D subset_rfl hD r
    rcases hd with rfl | ⟨hd, rfl⟩
    · exact ⟨B', N', c'', h'', q'', r', Or.inl e1.symm⟩
    · exact ⟨B', N', c'', h'', q'', r', Or.inr ⟨hdiv hd, e2.symm⟩⟩
  · rintro ⟨B, N, c', h', q', r, hd⟩
    obtain ⟨B', N', c'', h'', q'', r', e1, e2, hdiv⟩ :=
      proof_segFam_dead_change hE hI hW hN c p (segKnown G c p) hD subset_rfl r
    rcases hd with rfl | ⟨hd, rfl⟩
    · exact ⟨B', N', c'', h'', q'', r', Or.inl e1.symm⟩
    · exact ⟨B', N', c'', h'', q'', r', Or.inr ⟨hdiv hd, e2.symm⟩⟩

end Named

end Machine

end SSA
