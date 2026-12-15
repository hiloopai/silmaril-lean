module

public import Silmaril.SSA.Krishnaswami.Seg.SegLoop.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegLoop.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

section Flag

variable {E : Env 𝔸 W}

theorem AExits.proof_flag_marks {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {s s' : E.flag.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E.flag D c h s B N x h' s') :
    ∀ m₁ : Seg.Mark, m₁.marked = (s : E.Q × Bool).2 → ∃ m : Seg.Mark,
      M.AExits E.marks D c h (E.withMarks (s : E.Q × Bool).1 m₁) B N x h'
        (E.withMarks (s' : E.Q × Bool).1 m) ∧ m.marked = (s' : E.Q × Bool).2 := by
  induction e with
  | ret D x h q => exact fun m₁ h1 => ⟨m₁, AExits.ret D x h _, h1⟩
  | step hj hs hj' hd _ ih =>
    intro m₁ h1
    obtain ⟨m, e', h2⟩ := ih m₁ h1
    exact ⟨m, AExits.step (E := E.marks) hj hs hj' hd e', h2⟩
  | @move D c h w h'' q q' q'' B N N' x acc hm hj hd hdh _ ih =>
    intro m₁ h1
    obtain ⟨m, e', h2⟩ := ih (m₁ * ⟨true, acc⟩) ((congrArg (· || acc) h1).trans hm.2.symm)
    exact ⟨m, AExits.move (E := E.marks)
      (q' := E.withMarks (q' : E.Q × Bool).1 (m₁ * ⟨true, acc⟩)) ⟨hm.1, rfl⟩ hj hd hdh e', h2⟩

theorem AExits.proof_marks_flag {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {s s' : E.marks.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E.marks D c h s B N x h' s') :
    M.AExits E.flag D c h
      (E.withFlag (s : E.Q × Seg.Mark).1 (s : E.Q × Seg.Mark).2.marked) B N x h'
      (E.withFlag (s' : E.Q × Seg.Mark).1 (s' : E.Q × Seg.Mark).2.marked) := by
  induction e with
  | ret D x h q => exact AExits.ret D x h _
  | step hj hs hj' hd _ ih => exact AExits.step (E := E.flag) hj hs hj' hd ih
  | @move D c h w h'' q q' q'' B N N' x acc hm hj hd hdh _ ih =>
    exact AExits.move (E := E.flag)
      (q' := E.withFlag (q' : E.Q × Seg.Mark).1 (q' : E.Q × Seg.Mark).2.marked)
      ⟨hm.1, congrArg Seg.Mark.marked hm.2⟩ hj hd hdh ih

end Flag

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

omit [NomSepAlg 𝔸 W] in
theorem proof_disjoint_state {D B N : Finset 𝔸} {q q' : E.FsQ} (hG : G ∪ supp q ⊆ D)
    (hB : Disjoint B (D ∪ N)) (hq : supp q' ⊆ G ∪ supp q ∪ N) (z : E.FsQ ⊕ E.FsQ)
    (hz : supp (𝔸 := 𝔸) z = supp q') : Disjoint B (supp z) := by
  rw [hz, Finset.disjoint_left]
  intro a ha ha'
  have h1 := Finset.disjoint_left.1 hB ha
  have h3 := hq ha'
  have h4 := @hG a
  simp only [Finset.mem_union] at h1 h3 h4
  grind

variable {sc : Finset 𝔸} {f : X → FsTree 𝔸 S (Y ⊕ X)}

local notation "𝓕" => (fun (x : X) (p : W × E.FsQ) => M.segFam E G (f x) p)

namespace LRep

variable {D C : Finset 𝔸} {x : X} {p : W × E.FsQ}

theorem proof_sub_sc (hr : LRep (E := E) G sc D C x p) : sc ⊆ D :=
  fun _ ha => hr.base (Finset.mem_union_right _ ha)

theorem proof_sub_G (hr : LRep (E := E) G sc D C x p) : G ⊆ D :=
  fun _ ha => hr.base (Finset.mem_union_left _ ha)

theorem proof_sub_state (hr : LRep (E := E) G sc D C x p) : G ∪ supp p.2 ⊆ D :=
  Finset.union_subset hr.proof_sub_G hr.state

theorem proof_known (hf : FunSupports (↑sc : Set 𝔸) fun x => (f x).1)
    (hr : LRep (E := E) G sc D C x p) : segKnown G (f x) p ⊆ D := by
  intro a ha
  have h1 : a ∈ supp (f x) → a ∈ sc ∪ supp x := fun h => supp_apply_subset hf x h
  have h2 := @hr.base a
  have h3 := @hr.res a
  have h4 := @hr.part a
  have h5 := @hr.state a
  simp only [segKnown, Finset.mem_union] at ha h1 h2 ⊢
  grind

theorem proof_next (hr : LRep (E := E) G sc D C x p) {B N : Finset 𝔸} {x' : X} {h' : W} {q' : E.FsQ}
    (hdis : Disjoint (B ∪ N) D) (hx : supp x' ⊆ D ∪ B ∪ N) (hh : supp h' ⊆ D ∪ B ∪ N)
    (hq : supp q' ⊆ G ∪ supp p.2 ∪ N) :
    LRep (E := E) G sc (D ∪ B ∪ N) (C ∪ (B ∪ N)) x' (h', q') where
  base := hr.base.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  res := hx
  part := hh
  state := fun a ha => by
    have h1 := hq ha
    have h2 := @hr.state a
    have h3 : a ∈ G → a ∈ D := fun h => hr.proof_sub_G h
    simp only [Finset.mem_union] at h1 ⊢
    grind
  apart := Finset.disjoint_union_left.2 ⟨hr.apart, hdis.mono_right hr.base⟩

theorem proof_aknown (hN : E.Named G) (hf : FunSupports (↑sc : Set 𝔸) fun x => (f x).1)
    (hr : LRep (E := E) G sc D C x p) : AKnown E D (f x).1 p.1 p.2.1 :=
  aKnown_plain hN (f x) p (hr.proof_known hf)

theorem proof_supports_state (hr : LRep (E := E) G sc D C x p) : Supports (↑D : Set 𝔸) p.2.1 :=
  fun π hπ => p.2.supports π fun a ha => hπ a (Finset.mem_coe.2 (hr.state (Finset.mem_coe.1 ha)))

theorem proof_loopDiv (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hN : E.Named G)
    (hf : FunSupports (↑sc : Set 𝔸) fun x => (f x).1) (hr : LRep (E := E) G sc D C x p)
    (hd : M.ADiv E D (Tree.dagger (fun x => (f x).1) x) p.1 p.2.1) :
    M.ALoopDiv (fun x => (f x).1) E.still D x p.1 p.2.1 :=
  ADiv.rounds hI hW hf hd (Finset.union_subset hr.proof_sub_sc hr.res) hr.part (hN.mono hr.proof_sub_G)
    hr.proof_supports_state

end LRep

section Body

variable (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hN : E.Named G)
  (hf : FunSupports (↑sc : Set 𝔸) fun x => (f x).1) {D C : Finset 𝔸} {x : X} {p : W × E.FsQ}

include hE hI hW hN hf

theorem proof_body_segFam (hr : LRep (E := E) G sc D C x p) :
    Seg.body 𝓕 (Res.mk C (x, p)) =
      Seg.Obs.map Seg.split (Seg.nuO C (M.segFam E G (f x) p)) := by
  unfold Seg.body
  rw [Seg.ext_mk (nsupp_segFam hE hI hW hN hf) hr.apart]

theorem proof_body_ex_of (hr : LRep (E := E) G sc D C x p) {B N : Finset 𝔸} {z : Y ⊕ X} {h' : W}
    {q' : E.Q} {m : Seg.Mark}
    (e : M.AExits E.marks D (f x).1 p.1 (E.withMarks p.2.1 1) B N z h' (E.withMarks q' m)) :
    ∃ q₀ : E.FsQ, q₀.1 = q' ∧
      (m, Seg.split (Res.mk (C ∪ (B ∪ N)) (z, (h', q₀)))) ∈
        (Seg.body 𝓕 (Res.mk C (x, p))).ex ∧
      Disjoint (B ∪ N) D ∧ supp z ⊆ D ∪ B ∪ N ∧ supp h' ⊆ D ∪ B ∪ N ∧
      supp q₀ ⊆ G ∪ supp p.2 ∪ N := by
  obtain ⟨q₀, hq₀, ho, hdis, hx, hh, hq⟩ := segFam_ex_of hE hI hW hN (f x) p (hr.proof_known hf) e
  refine ⟨q₀, hq₀, ?_, hdis, hx, hh, hq⟩
  rw [proof_body_segFam hE hI hW hN hf hr]
  exact ⟨Res.mk (C ∪ (B ∪ N)) (z, (h', q₀)), ⟨Res.mk (B ∪ N) (z, (h', q₀)), ho, rfl⟩, rfl⟩

theorem proof_body_ex_run (hr : LRep (E := E) G sc D C x p) {m : Seg.Mark}
    {e' : Res 𝔸 (Y × (W × E.FsQ)) ⊕ Res 𝔸 (X × (W × E.FsQ))}
    (he : (m, e') ∈ (Seg.body 𝓕 (Res.mk C (x, p))).ex) :
    ∃ (B N : Finset 𝔸) (z : Y ⊕ X) (h' : W) (q' : E.FsQ),
      M.AExits E.marks D (f x).1 p.1 (E.withMarks p.2.1 1) B N z h' (E.withMarks q'.1 m) ∧
      e' = Seg.split (Res.mk (C ∪ (B ∪ N)) (z, (h', q'))) ∧
      Disjoint (B ∪ N) D ∧ supp z ⊆ D ∪ B ∪ N ∧ supp h' ⊆ D ∪ B ∪ N ∧
      supp q' ⊆ G ∪ supp p.2 ∪ N := by
  rw [proof_body_segFam hE hI hW hN hf hr] at he
  obtain ⟨o, ⟨o', ho', rfl⟩, rfl⟩ := he
  obtain ⟨B, N, z, h', q', e, rfl, hdis, hx, hh, hq⟩ :=
    segFam_ex_run hE hI hW hN (f x) p (hr.proof_known hf) ho'
  exact ⟨B, N, z, h', q', e, rfl, hdis, hx, hh, hq⟩

theorem proof_body_inr_of (hr : LRep (E := E) G sc D C x p) {B N : Finset 𝔸} {x' : X} {h' : W}
    {q' : E.Q} {m : Seg.Mark}
    (e : M.AExits E.marks D (f x).1 p.1 (E.withMarks p.2.1 1) B N (Sum.inr x') h'
      (E.withMarks q' m)) :
    ∃ q₀ : E.FsQ, q₀.1 = q' ∧
      (m, Sum.inr (Res.mk (C ∪ (B ∪ N)) (x', (h', q₀)))) ∈ (Seg.body 𝓕 (Res.mk C (x, p))).ex ∧
      Disjoint (B ∪ N) D ∧ LRep (E := E) G sc (D ∪ B ∪ N) (C ∪ (B ∪ N)) x' (h', q₀) ∧
      supp q₀ ⊆ G ∪ supp p.2 ∪ N := by
  obtain ⟨q₀, hq₀, hmem, hdis, hx, hh, hq⟩ := proof_body_ex_of hE hI hW hN hf hr e
  rw [Seg.supp_inr] at hx
  exact ⟨q₀, hq₀, hmem, hdis, hr.proof_next hdis hx hh hq, hq⟩

theorem proof_body_inr_run (hr : LRep (E := E) G sc D C x p) {m : Seg.Mark}
    {k' : Res 𝔸 (X × (W × E.FsQ))}
    (he : (m, Sum.inr k') ∈ (Seg.body 𝓕 (Res.mk C (x, p))).ex) :
    ∃ (B N : Finset 𝔸) (x' : X) (h' : W) (q' : E.FsQ),
      M.AExits E.marks D (f x).1 p.1 (E.withMarks p.2.1 1) B N (Sum.inr x') h'
        (E.withMarks q'.1 m) ∧
      k' = Res.mk (C ∪ (B ∪ N)) (x', (h', q')) ∧ Disjoint (B ∪ N) D ∧
      LRep (E := E) G sc (D ∪ B ∪ N) (C ∪ (B ∪ N)) x' (h', q') := by
  obtain ⟨B, N, z, h', q', e, hsp, hdis, hx, hh, hq⟩ := proof_body_ex_run hE hI hW hN hf hr he
  cases z with
  | inl y =>
    rw [Seg.split_mk_inl] at hsp
    exact (Sum.inr_ne_inl hsp).elim
  | inr x' =>
    rw [Seg.split_mk_inr] at hsp
    rw [Seg.supp_inr] at hx
    exact ⟨B, N, x', h', q', e, Sum.inr.inj hsp, hdis, hr.proof_next hdis hx hh hq⟩

theorem proof_body_inl_run (hr : LRep (E := E) G sc D C x p) {m : Seg.Mark}
    {o : Res 𝔸 (Y × (W × E.FsQ))}
    (he : (m, Sum.inl o) ∈ (Seg.body 𝓕 (Res.mk C (x, p))).ex) :
    ∃ (B N : Finset 𝔸) (y : Y) (h' : W) (q' : E.FsQ),
      M.AExits E.marks D (f x).1 p.1 (E.withMarks p.2.1 1) B N (Sum.inl y) h'
        (E.withMarks q'.1 m) ∧
      o = Res.mk (C ∪ (B ∪ N)) (y, (h', q')) := by
  obtain ⟨B, N, z, h', q', e, hsp, -⟩ := proof_body_ex_run hE hI hW hN hf hr he
  cases z with
  | inl y =>
    rw [Seg.split_mk_inl] at hsp
    exact ⟨B, N, y, h', q', e, Sum.inl.inj hsp⟩
  | inr x' =>
    rw [Seg.split_mk_inr] at hsp
    exact (Sum.inl_ne_inr hsp).elim

theorem proof_body_dead_iff (hr : LRep (E := E) G sc D C x p) (d : Res 𝔸 (E.FsQ ⊕ E.FsQ)) :
    d ∈ (Seg.body 𝓕 (Res.mk C (x, p))).dead ↔
      ∃ d₀, d₀ ∈ (M.segFam E G (f x) p).dead ∧ Res.nu C d₀ = d := by
  rw [proof_body_segFam hE hI hW hN hf hr]
  exact Iff.rfl

theorem proof_dagger_ex_of {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {h h' : W} {s s' : E.marks.Q}
    {B N : Finset 𝔸} {y : Y} (r : M.ARExits (fun x => (f x).1) E.marks D e h s B N y h' s') :
    ∀ (C : Finset 𝔸) (x : X) (q : E.FsQ), e = (f x).1 → (s : E.Q × Seg.Mark).1 = q.1 →
      LRep (E := E) G sc D C x (h, q) →
      ∃ (q₀ : E.FsQ) (m : Seg.Mark), q₀.1 = (s' : E.Q × Seg.Mark).1 ∧
        (s' : E.Q × Seg.Mark).2 = (s : E.Q × Seg.Mark).2 * m ∧
        (m, Res.mk (C ∪ (B ∪ N)) (y, (h', q₀))) ∈
          (Seg.Obs.dagger (Seg.labK (E.nenv hN).div) (Seg.body 𝓕) (Res.mk C (x, (h, q)))).ex := by
  induction r with
  | @done D e h h' s s' B N y e₀ =>
    rintro C x q rfl hq hr
    obtain ⟨sq, sm⟩ := s
    obtain ⟨sq', sm'⟩ := s'
    obtain rfl : sq = q.1 := hq
    obtain ⟨m, hm, e₁⟩ := AExits.marks_one e₀
    obtain ⟨q₀, hq₀, hmem, -⟩ := proof_body_ex_of hE hI hW hN hf hr e₁
    exact ⟨q₀, m, hq₀, hm, 1, _, m, Seg.Obs.Reach.refl _, hmem, (one_mul m).symm⟩
  | @next D e h h₁ h' s s₁ s' B₁ N₁ B₂ N₂ x' y e₁ _ ih =>
    rintro C x q rfl hq hr
    obtain ⟨sq, sm⟩ := s
    obtain ⟨sq₁, sm₁⟩ := s₁
    obtain rfl : sq = q.1 := hq
    obtain ⟨m₁, hm₁, e₁'⟩ := AExits.marks_one e₁
    obtain ⟨q₁, hq₁, hmem, hdis, hr', -⟩ := proof_body_inr_of hE hI hW hN hf hr e₁'
    obtain ⟨q₀, m₂, hq₀, hm₂, ma, k₂, mb, hreach, hex, hmab⟩ :=
      ih (C ∪ (B₁ ∪ N₁)) x' q₁ rfl hq₁.symm hr'
    have hm₁' : sm₁ = sm * m₁ := hm₁
    have hmab' : m₂ = ma * mb := hmab
    refine ⟨q₀, m₁ * m₂, hq₀, ?_, m₁ * ma, k₂, mb, Seg.Obs.Reach.head hmem hreach, ?_, ?_⟩
    · rw [hm₂, hm₁', mul_assoc]
    · have eC : C ∪ (B₁ ∪ N₁) ∪ (B₂ ∪ N₂) = C ∪ (B₁ ∪ B₂ ∪ (N₁ ∪ N₂)) := by grind
      rw [← eC]
      exact hex
    · show m₁ * m₂ = m₁ * ma * mb
      rw [hmab', mul_assoc]

theorem proof_dagger_ex_run {m₁ : Seg.Mark} {k k₁ : Res 𝔸 (X × (W × E.FsQ))}
    (hr : Seg.Obs.Reach (Seg.body 𝓕) m₁ k k₁) :
    ∀ {m₂ : Seg.Mark} {o : Res 𝔸 (Y × (W × E.FsQ))},
      (m₂, Sum.inl o) ∈ (Seg.body 𝓕 k₁).ex →
      ∀ (D C : Finset 𝔸) (x : X) (p : W × E.FsQ), k = Res.mk C (x, p) →
        LRep (E := E) G sc D C x p →
        ∃ (B N : Finset 𝔸) (y : Y) (h' : W) (q' : E.FsQ),
          M.AExits E.marks D (Tree.dagger (fun x => (f x).1) x) p.1 (E.withMarks p.2.1 1) B N y
            h' (E.withMarks q'.1 (m₁ * m₂)) ∧
          o = Res.mk (C ∪ (B ∪ N)) (y, (h', q')) := by
  induction hr with
  | refl z =>
    rintro m₂ o hex D C x p rfl hrep
    obtain ⟨B, N, y, h', q', e, rfl⟩ := proof_body_inl_run hE hI hW hN hf hrep hex
    have e' := AExits.bind hf.resume e hrep.proof_sub_sc (AExits.ret _ y h' _)
    rw [← Tree.dagger_fix (fun x => (f x).1) x, Finset.union_empty, Finset.union_empty] at e'
    refine ⟨B, N, y, h', q', ?_, rfl⟩
    rw [one_mul]
    exact e'
  | @head m m' z z₁ z₂ hm hr' ih =>
    rintro m₂ o hex D C x p rfl hrep
    obtain ⟨B₁, N₁, x', h₁, q₁, e₁, rfl, hdis, hrep'⟩ := proof_body_inr_run hE hI hW hN hf hrep hm
    obtain ⟨B₂, N₂, y, h', q', e₂, rfl⟩ := ih hex _ _ x' (h₁, q₁) rfl hrep'
    have e := AExits.bind hf.resume e₁ hrep.proof_sub_sc (e₂.marks_from m)
    rw [← Tree.dagger_fix (fun x => (f x).1) x, ← mul_assoc] at e
    exact ⟨B₁ ∪ B₂, N₁ ∪ N₂, y, h', q', e,
      congrArg (fun C => Res.mk C (y, (h', q'))) (by grind)⟩

theorem proof_dagger_div_of (hrep : LRep (E := E) G sc D C x p)
    (hd : M.ADiv E D (Tree.dagger (fun x => (f x).1) x) p.1 p.2.1) :
    Res.mk C (Sum.inr p.2 : E.FsQ ⊕ E.FsQ) ∈
      (Seg.Obs.dagger (Seg.labK (E.nenv hN).div) (Seg.body 𝓕) (Res.mk C (x, p))).dead := by
  have hl := hrep.proof_loopDiv hI hW hN hf hd
  by_cases H : ∃ m k₁, Seg.Obs.Reach (Seg.body 𝓕) m (Res.mk C (x, p)) k₁ ∧
      Res.mk C (Sum.inr p.2 : E.FsQ ⊕ E.FsQ) ∈ (Seg.body 𝓕 k₁).dead
  · obtain ⟨m, k₁, hr, hd⟩ := H
    exact ⟨m, k₁, hr, Or.inl hd⟩
  · obtain ⟨d, hd⟩ : ∃ d : Res 𝔸 (E.FsQ ⊕ E.FsQ), d = Res.mk C (Sum.inr p.2) := ⟨_, rfl⟩
    rw [← hd] at H ⊢
    refine ⟨1, _, Seg.Obs.Reach.refl _, Or.inr ⟨fun z => ∃ (D C : Finset 𝔸) (x : X)
      (p : W × E.FsQ), z = Res.mk C (x, p) ∧ LRep (E := E) G sc D C x p ∧
      M.ALoopDiv (fun x => (f x).1) E.still D x p.1 p.2.1 ∧ d = Res.mk C (Sum.inr p.2) ∧
      ¬ ∃ m k₁, Seg.Obs.Reach (Seg.body 𝓕) m z k₁ ∧ d ∈ (Seg.body 𝓕 k₁).dead,
      ⟨D, C, x, p, rfl, hrep, hl, hd, H⟩, ?_⟩⟩
    rintro z ⟨D, C, x, p, rfl, hrep, hl, hd, H⟩
    refine ⟨hd, ?_⟩
    rcases hl.unfold with hdiv | ⟨B, N, x', h', q', es, hl'⟩
    · refine (H ⟨1, _, Seg.Obs.Reach.refl _, ?_⟩).elim
      rw [proof_body_dead_iff hE hI hW hN hf hrep]
      refine ⟨Res.mk ∅ (Sum.inr p.2), (segFam_dead_iff hE hI hW hN (f x) p (hrep.proof_known hf) _).2
        ⟨∅, ∅, _, p.1, p.2, ARuns.refl _ _ _ _, Or.inr ⟨?_, rfl⟩⟩, ?_⟩
      · rw [Finset.union_empty, Finset.union_empty]
        exact hdiv
      · rw [hd, Res.nu_mk, Finset.union_empty]
    · obtain ⟨rfl, rfl⟩ := es.runs.still_state
      have e := es.still_marks 1
      obtain ⟨q₀, hq₀, hmem, hdis, hrep', -⟩ := proof_body_inr_of hE hI hW hN hf hrep e
      obtain rfl : q₀ = p.2 := Subtype.ext hq₀
      refine ⟨1, _, hmem, rfl, _, _, x', (h', p.2), rfl, hrep', hl', ?_, ?_⟩
      · rw [hd]
        refine Seg.mk_eq_of_disjoint (B := B) ?_ fun a ha => ?_
        · rw [Seg.supp_inr]
          exact (Finset.disjoint_union_left.1 hdis).1.mono_right hrep.state
        · simp only [Finset.mem_union, Finset.notMem_empty, or_false]
          grind
      · rintro ⟨m, k₁, hr, hd'⟩
        exact H ⟨1 * m, k₁, Seg.Obs.Reach.head hmem hr, hd'⟩

theorem proof_silAt_loopDiv {d : Res 𝔸 (E.FsQ ⊕ E.FsQ)} (hrep : LRep (E := E) G sc D C x p)
    (hs : Seg.Obs.SilAt (Seg.labK (E.nenv hN).div) (Seg.body 𝓕) d (Res.mk C (x, p))) :
    M.ALoopDiv (fun x => (f x).1) E.still D x p.1 p.2.1 := by
  refine ⟨fun D x h q => ∃ (C : Finset 𝔸) (qf : E.FsQ), qf.1 = q ∧
    LRep (E := E) G sc D C x (h, qf) ∧
    Seg.Obs.SilAt (Seg.labK (E.nenv hN).div) (Seg.body 𝓕) d (Res.mk C (x, (h, qf))),
    ⟨C, p.2, rfl, hrep, hs⟩, ?_⟩
  rintro D x h q ⟨C, qf, rfl, hrep, hs⟩
  obtain ⟨-, m, z', hm, hmv, hs'⟩ := hs.unfold
  obtain ⟨B, N, x', h', q', e, rfl, hdis, hrep'⟩ := proof_body_inr_run hE hI hW hN hf hrep hm
  exact Or.inr ⟨B, N, x', h', q'.1, e.marks_still rfl hmv, C ∪ (B ∪ N), q', rfl, hrep', hs'⟩

theorem proof_dagger_dead_of {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {t' : Tree S.R Y} {h h' : W}
    {q q' : E.Q} {B N : Finset 𝔸} (r : M.ARRuns (fun x => (f x).1) E D e h q B N t' h' q') :
    ∀ (C : Finset 𝔸) (x : X) (qf : E.FsQ), e = (f x).1 → q = qf.1 →
      LRep (E := E) G sc D C x (h, qf) →
      ∃ q₀ : E.FsQ, q₀.1 = q' ∧ supp q₀ ⊆ G ∪ supp qf ∪ N ∧
        Res.mk (C ∪ (B ∪ N)) (Sum.inl q₀) ∈
          (Seg.Obs.dagger (Seg.labK (E.nenv hN).div) (Seg.body 𝓕)
            (Res.mk C (x, (h, qf)))).dead ∧
        (M.ADiv E (D ∪ B ∪ N) t' h' q' → Res.mk (C ∪ (B ∪ N)) (Sum.inr q₀) ∈
          (Seg.Obs.dagger (Seg.labK (E.nenv hN).div) (Seg.body 𝓕)
            (Res.mk C (x, (h, qf)))).dead) := by
  induction r with
  | @here D e e' h h' q q' B N r₁ =>
    rintro C x qf rfl rfl hrep
    have hqs : Supports (↑(G ∪ supp qf ∪ N) : Set 𝔸) q' :=
      r₁.state_supports (hN.mono Finset.subset_union_left) (supports_of_segKnown (h, qf))
    obtain ⟨q₀, rfl, hq₀s⟩ : ∃ q₀ : E.FsQ, q₀.1 = q' ∧ supp q₀ ⊆ G ∪ supp qf ∪ N :=
      ⟨Env.FsQ.of q' hqs, rfl, Env.FsQ.supp_of_subset q' hqs⟩
    have kn := hrep.proof_aknown hN hf
    have hB : ∀ z : E.FsQ ⊕ E.FsQ, supp (𝔸 := 𝔸) z = supp q₀ →
        Res.mk (C ∪ (B ∪ N)) z = Res.nu C (Res.mk N z) := by
      intro z hz
      rw [Res.nu_mk]
      refine Seg.mk_eq_of_disjoint (proof_disjoint_state hrep.proof_sub_state r₁.disjoint hq₀s z hz)
        fun a ha => ?_
      simp only [Finset.mem_union]
      grind
    refine ⟨q₀, rfl, hq₀s, ?_, ?_⟩
    · rw [hB _ (Seg.supp_inl _)]
      exact ⟨1, _, Seg.Obs.Reach.refl _, Or.inl ((proof_body_dead_iff hE hI hW hN hf hrep _).2
        ⟨_, (segFam_dead_iff hE hI hW hN (f x) (h, qf) (hrep.proof_known hf) _).2
          ⟨B, N, e', h', q₀, r₁, Or.inl rfl⟩, rfl⟩)⟩
    · intro hdiv
      rcases ADiv.of_bind hI hW (r₁.known hI hW kn) hdiv with h1 | ⟨B₁, z, h₁, es, hd₁⟩
      · rw [hB _ (Seg.supp_inr _)]
        exact ⟨1, _, Seg.Obs.Reach.refl _, Or.inl ((proof_body_dead_iff hE hI hW hN hf hrep _).2
          ⟨_, (segFam_dead_iff hE hI hW hN (f x) (h, qf) (hrep.proof_known hf) _).2
            ⟨B, N, e', h', q₀, r₁, Or.inr ⟨h1, rfl⟩⟩, rfl⟩)⟩
      · cases z with
        | inl y => exact (ADiv.not_ret (x := y) hd₁).elim
        | inr x'' =>
          have e₁ := (r₁.trans es.of_still.runs).exits rfl
          obtain ⟨m₁, hm₁⟩ := e₁.to_marks
          have e₁' := hm₁ 1
          obtain ⟨q₁, hq₁, hmem, hdis, hrep', -⟩ := proof_body_inr_of hE hI hW hN hf hrep e₁'
          obtain rfl : q₁ = q₀ := Subtype.ext hq₁
          have hdd := proof_dagger_div_of hE hI hW hN hf hrep' (hd₁.anti (by
            intro a ha
            simp only [Finset.mem_union, Finset.notMem_empty, or_false] at ha ⊢
            grind))
          have hdd' := Seg.Obs.dagger_dead_head hmem hdd
          have ecl : Res.mk (C ∪ (B ∪ B₁ ∪ (N ∪ ∅))) (Sum.inr q₁ : E.FsQ ⊕ E.FsQ) =
              Res.mk (C ∪ (B ∪ N)) (Sum.inr q₁) := by
            refine Seg.mk_eq_of_disjoint (B := B ∪ B₁) (proof_disjoint_state hrep.proof_sub_state
              (N := N) ?_ hq₀s _ (Seg.supp_inr _)) fun a ha => ?_
            · have := e₁.disjoint
              rwa [Finset.union_empty] at this
            · simp only [Finset.mem_union, Finset.notMem_empty, or_false] at ha ⊢
              grind
          rw [← ecl]
          exact hdd'
  | @next D e t' h h₁ h' q q₁ q' B₁ N₁ B₂ N₂ x' e₁ _ ih =>
    rintro C x qf rfl rfl hrep
    obtain ⟨m₁, hm₁⟩ := e₁.to_marks
    have e₁' := hm₁ 1
    obtain ⟨q₁f, hq₁, hmem, hdis, hrep', hq₁s⟩ := proof_body_inr_of hE hI hW hN hf hrep e₁'
    obtain ⟨q₀, hq₀, hq₀s, hcov, hdiv⟩ := ih (C ∪ (B₁ ∪ N₁)) x' q₁f rfl hq₁.symm hrep'
    have eC : C ∪ (B₁ ∪ N₁) ∪ (B₂ ∪ N₂) = C ∪ (B₁ ∪ B₂ ∪ (N₁ ∪ N₂)) := by grind
    rw [eC] at hcov hdiv
    refine ⟨q₀, hq₀, ?_, Seg.Obs.dagger_dead_head hmem hcov,
      fun hd => Seg.Obs.dagger_dead_head hmem (hdiv (hd.anti ?_))⟩
    · intro a ha
      have h1 := hq₀s ha
      have h2 := @hq₁s a
      simp only [Finset.mem_union] at h1 h2 ⊢
      grind
    · intro a ha
      simp only [Finset.mem_union] at ha ⊢
      grind

theorem proof_dagger_dead_run {m₁ : Seg.Mark} {k k₁ : Res 𝔸 (X × (W × E.FsQ))}
    (hr : Seg.Obs.Reach (Seg.body 𝓕) m₁ k k₁) :
    ∀ {d : Res 𝔸 (E.FsQ ⊕ E.FsQ)}, (d ∈ (Seg.body 𝓕 k₁).dead ∨
        Seg.Obs.SilAt (Seg.labK (E.nenv hN).div) (Seg.body 𝓕) d k₁) →
      ∀ (D C : Finset 𝔸) (x : X) (p : W × E.FsQ), k = Res.mk C (x, p) →
        LRep (E := E) G sc D C x p →
        ∃ (B N : Finset 𝔸) (t' : Tree S.R Y) (h' : W) (q' : E.FsQ),
          M.ARuns E D (Tree.dagger (fun x => (f x).1) x) p.1 p.2.1 B N t' h' q'.1 ∧
          Disjoint B (supp q') ∧
          (d = Res.mk (C ∪ (B ∪ N)) (Sum.inl q') ∨
            (M.ADiv E (D ∪ B ∪ N) t' h' q'.1 ∧ d = Res.mk (C ∪ (B ∪ N)) (Sum.inr q'))) := by
  induction hr with
  | refl z =>
    rintro d hd D C x p rfl hrep
    rcases hd with hd | hs
    · rw [proof_body_dead_iff hE hI hW hN hf hrep] at hd
      obtain ⟨d₀, hd₀, rfl⟩ := hd
      obtain ⟨B, N, c', h', q', r, hd₀⟩ :=
        (segFam_dead_iff hE hI hW hN (f x) p (hrep.proof_known hf) d₀).1 hd₀
      have r' := r.bind_left hf.resume hrep.proof_sub_sc
      rw [← Tree.dagger_fix (fun x => (f x).1) x] at r'
      have hq' : supp q' ⊆ G ∪ supp p.2 ∪ N := Env.FsQ.supp_subset
        (r.state_supports (hN.mono Finset.subset_union_left) (supports_of_segKnown p))
      have hBq : Disjoint B (supp q') := by
        have := proof_disjoint_state hrep.proof_sub_state r.disjoint hq' (Sum.inl q') (Seg.supp_inl _)
        rwa [Seg.supp_inl] at this
      have hB : ∀ z : E.FsQ ⊕ E.FsQ, supp (𝔸 := 𝔸) z = supp q' →
          Res.nu C (Res.mk N z) = Res.mk (C ∪ (B ∪ N)) z := by
        intro z hz
        rw [Res.nu_mk]
        refine Seg.mk_eq_of_disjoint (proof_disjoint_state hrep.proof_sub_state r.disjoint hq' z hz)
          fun a ha => ?_
        simp only [Finset.mem_union]
        grind
      refine ⟨B, N, _, h', q', r', hBq, ?_⟩
      rcases hd₀ with rfl | ⟨hdiv, rfl⟩
      · exact Or.inl (hB _ (Seg.supp_inl _))
      · exact Or.inr ⟨ADiv.bind_left hf.resume (hrep.proof_sub_sc.trans
          (Finset.subset_union_left.trans Finset.subset_union_left)) hdiv,
          hB _ (Seg.supp_inr _)⟩
    · have hl := proof_silAt_loopDiv hE hI hW hN hf hrep hs
      have hdiv := ALoopDiv.div hf hrep.proof_sub_sc hl
      have hd : d = Res.mk C (Sum.inr p.2) := hs.unfold.1
      refine ⟨∅, ∅, _, p.1, p.2, ARuns.refl _ _ _ _, Finset.disjoint_empty_left _, Or.inr ⟨?_, ?_⟩⟩
      · rw [Finset.union_empty, Finset.union_empty]
        exact hdiv
      · rw [hd, Finset.union_empty, Finset.union_empty]
  | @head m m' z z₁ z₂ hm hr' ih =>
    rintro d hd D C x p rfl hrep
    obtain ⟨B₁, N₁, x', h₁, q₁, e₁, rfl, hdis, hrep'⟩ := proof_body_inr_run hE hI hW hN hf hrep hm
    obtain ⟨B₂, N₂, t', h', q', r₂, hBq, hd⟩ := ih hd _ _ x' (h₁, q₁) rfl hrep'
    have r := e₁.of_marks.bind_runs hf.resume hrep.proof_sub_sc r₂
    rw [← Tree.dagger_fix (fun x => (f x).1) x] at r
    have eC : C ∪ (B₁ ∪ N₁) ∪ (B₂ ∪ N₂) = C ∪ (B₁ ∪ B₂ ∪ (N₁ ∪ N₂)) := by grind
    have hq' : supp q' ⊆ G ∪ supp p.2 ∪ (N₁ ∪ N₂) := Env.FsQ.supp_subset
      (r.state_supports (hN.mono Finset.subset_union_left) (supports_of_segKnown p))
    have hBq' : Disjoint (B₁ ∪ B₂) (supp q') := by
      have := proof_disjoint_state hrep.proof_sub_state r.disjoint hq' (Sum.inl q') (Seg.supp_inl _)
      rwa [Seg.supp_inl] at this
    refine ⟨B₁ ∪ B₂, N₁ ∪ N₂, t', h', q', r, hBq', ?_⟩
    rw [← eC]
    rcases hd with rfl | ⟨hdiv, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨hdiv.anti ?_, rfl⟩
      intro a ha
      simp only [Finset.mem_union] at ha ⊢
      grind

end Body

end Machine

end SSA
