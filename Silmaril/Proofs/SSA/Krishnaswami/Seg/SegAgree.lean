module

public import Silmaril.SSA.Krishnaswami.Seg.SegAgree.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegAgree.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

namespace Seg

section

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {A B₀ C₀ : Type*} [Nominal 𝔸 A]
  [Nominal 𝔸 B₀] [Nominal 𝔸 C₀]

theorem proof_mk_exit_congr {B B' N F : Finset 𝔸} {x x' : A} {h h' : B₀} {z : C₀}
    (he : Res.mk B (x, h) = Res.mk B' (x', h')) (hB : Disjoint B F) (hB' : Disjoint B' F)
    (hN : N ⊆ F) (hz : supp z ⊆ F) :
    Res.mk (B ∪ N) (x, (h, z)) = Res.mk (B' ∪ N) (x', (h', z)) := by
  obtain ⟨π, hπ, hF, hfix, hmem⟩ := Res.exists_perm_of_mk_eq he F hB hB'
  have hz' : π • z = z := smul_eq_of_fixes_supp fun a ha => hF a (hz ha)
  have hx : π • x = x' := congrArg Prod.fst hπ
  have hh : π • h = h' := congrArg Prod.snd hπ
  refine Res.mk_eq_mk.2 ⟨π, ?_, fun a ha => ?_⟩
  · show (π • x, (π • h, π • z)) = _
    rw [hx, hh, hz']
  · have ha' : a ∈ supp (x, h) ∨ a ∈ supp z := by
      rw [supp_prod, supp_prod, Finset.mem_union, Finset.mem_union] at ha
      rw [supp_prod, Finset.mem_union]
      tauto
    have hNa : a ∈ N → π a = a := fun h => hF a (hN h)
    have hNb : π a ∈ N → a ∈ N := fun h => by
      have h1 : π (π a) = π a := hF _ (hN h)
      have h2 : π a = a := π.injective h1
      rwa [h2] at h
    show (a ∉ B ∪ N → π a = a) ∧ (a ∈ B ∪ N ↔ π a ∈ B' ∪ N)
    simp only [Finset.mem_union]
    rcases ha' with hxa | hza
    · have h1 := hmem a hxa
      have h2 := hfix a hxa
      refine ⟨fun hn => h2 fun hb => hn (Or.inl hb), ?_, ?_⟩
      · rintro (h3 | h3)
        · exact Or.inl (h1.1 h3)
        · exact Or.inr (by rw [hNa h3]; exact h3)
      · rintro (h3 | h3)
        · exact Or.inl (h1.2 h3)
        · exact Or.inr (hNb h3)
    · have haF := hz hza
      have e : π a = a := hF a haF
      rw [e]
      have h1 : a ∉ B := fun h => Finset.disjoint_left.1 hB h haF
      have h2 : a ∉ B' := fun h => Finset.disjoint_left.1 hB' h haF
      tauto

theorem proof_mk_inl_ne_inr {N N' : Finset 𝔸} {x : A} {y : B₀} :
    Res.mk N (Sum.inl x : A ⊕ B₀) ≠ Res.mk N' (Sum.inr y) := by
  intro h
  obtain ⟨π, hπ, -⟩ := Res.mk_eq_mk.1 h
  rw [Sum.smul_inl] at hπ
  exact Sum.inl_ne_inr hπ

end

end Seg

section Forward

universe u

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]
  {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

omit [NomSepAlg 𝔸 W] in
theorem proof_mk_state_congr {D N N' : Finset 𝔸} {q q' : E.FsQ} (hG : G ∪ supp q ⊆ D)
    (hN : Disjoint N D) (hN' : Disjoint N' D) (hq : supp q' ⊆ G ∪ supp q ∪ N)
    (hq' : supp q' ⊆ G ∪ supp q ∪ N') (z : E.FsQ ⊕ E.FsQ) (hz : supp (𝔸 := 𝔸) z = supp q') :
    Res.mk N z = Res.mk N' z := by
  refine Res.mk_congr fun a ha => ?_
  rw [hz] at ha
  have h1 := hq ha
  have h2 := hq' ha
  have h3 := @hG a
  have h4 : a ∈ N → a ∉ D := fun h => Finset.disjoint_left.1 hN h
  have h5 : a ∈ N' → a ∉ D := fun h => Finset.disjoint_left.1 hN' h
  simp only [Finset.mem_union] at h1 h2 h3
  grind

theorem RefNom.proof_le (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {s : Finset 𝔸} {c c' : FsTree 𝔸 S X} {h : W} (hr : M.RefNom s c.1 c'.1 h)
    (hN : E.Named G) (q : E.FsQ) (hfit : E.Fits h q.1) :
    Seg.Obs.Le (M.segFam E G c (h, q)) (M.segFam E G c' (h, q)) := by
  obtain ⟨D, hD⟩ : ∃ D : Finset 𝔸,
      D = segKnown G c (h, q) ∪ segKnown G c' (h, q) ∪ s := ⟨_, rfl⟩
  have hDc : segKnown G c (h, q) ⊆ D := by
    rw [hD]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have hDc' : segKnown G c' (h, q) ⊆ D := by
    rw [hD]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  have hs : s ⊆ D := by
    rw [hD]
    exact Finset.subset_union_right
  clear hD
  have hGq : G ∪ supp q ⊆ D := fun a ha => hDc (by
    simp only [segKnown, Finset.mem_union] at ha ⊢
    tauto)
  have hG : G ⊆ D := Finset.subset_union_left.trans hGq
  have hq : Supports (↑D : Set 𝔸) q.1 := (aKnown_plain hN c (h, q) hDc).state
  have hND : E.Named D := hN.mono hG
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, o⟩ ho
    obtain ⟨B, N, x, h', q', e, rfl, hdis, hx, hh, hq'⟩ :=
      segFam_ex_run hE hI hW hN c (h, q) hDc ho
    obtain ⟨B', x', h'', e', heq⟩ := hr.exits E.marks D (E.withMarks q.1 1) hs hND.marks
      ((Env.supports_marks 1).2 hq) hfit N (E.withMarks q'.1 m) _ ⟨B, x, h', e, rfl⟩
    obtain ⟨q₀, hq₀, hmem, -⟩ := segFam_ex_of hE hI hW hN c' (h, q) hDc' e'
    obtain rfl : q₀ = q' := Subtype.ext hq₀
    have hcl : Res.mk (B ∪ N) (x, (h', q₀)) = Res.mk (B' ∪ N) (x', (h'', q₀)) :=
      Seg.proof_mk_exit_congr (F := D ∪ N) heq e.disjoint e'.disjoint Finset.subset_union_right
        (hq'.trans (Finset.union_subset_union_left hGq))
    show (m, Res.mk (B ∪ N) (x, (h', q₀))) ∈ _
    rw [hcl]
    exact hmem
  · intro d hd
    rw [segFam_dead_iff hE hI hW hN c (h, q) hDc] at hd
    rw [segFam_dead_iff hE hI hW hN c' (h, q) hDc']
    obtain ⟨B, N, t, h', q', r, hd⟩ := hd
    have hq's : supp q' ⊆ G ∪ supp q ∪ N := Env.FsQ.supp_subset
      (r.state_supports (hN.mono Finset.subset_union_left) (supports_of_segKnown (h, q)))
    rcases hd with rfl | ⟨hdiv, rfl⟩
    · obtain ⟨D', t', h'', r'⟩ := hr.covers E D q.1 hs hND hq hfit q'.1 ⟨_, _, _, r.reach⟩
      obtain ⟨B', N', r'', -⟩ := ARuns.of_reach r'
      have hq's' : supp q' ⊆ G ∪ supp q ∪ N' := Env.FsQ.supp_subset
        (r''.state_supports (hN.mono Finset.subset_union_left) (supports_of_segKnown (h, q)))
      exact ⟨B', N', t', h'', q', r'', Or.inl (proof_mk_state_congr hGq r.names_disjoint
        r''.names_disjoint hq's hq's' _ (Seg.supp_inl _))⟩
    · obtain ⟨D', t', h'', r', hdiv'⟩ :=
        hr.divAt E D q.1 hs hND hq hfit q'.1 ⟨_, _, _, r.reach, hdiv⟩
      obtain ⟨B', N', r'', rfl⟩ := ARuns.of_reach r'
      have hq's' : supp q' ⊆ G ∪ supp q ∪ N' := Env.FsQ.supp_subset
        (r''.state_supports (hN.mono Finset.subset_union_left) (supports_of_segKnown (h, q)))
      exact ⟨B', N', t', h'', q', r'', Or.inr ⟨hdiv', proof_mk_state_congr hGq r.names_disjoint
        r''.names_disjoint hq's hq's' _ (Seg.supp_inr _)⟩⟩
  · intro hi
    rw [segFam_inf_iff hE hI hW hN c (h, q) hDc] at hi
    rw [segFam_inf_iff hE hI hW hN c' (h, q) hDc']
    exact hr.infs E D q.1 hs hND hq hfit hi

theorem AgreeNom.proof_segFam_eq (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {s : Finset 𝔸} {c c' : FsTree 𝔸 S X} {h : W} (ha : M.AgreeNom s c.1 c'.1 h)
    (hN : E.Named G) (q : E.FsQ) (hfit : E.Fits h q.1) :
    M.segFam E G c (h, q) = M.segFam E G c' (h, q) :=
  Seg.Obs.Le.antisymm ((agreeNom_iff.1 ha).1.proof_le hE hI hW hN q hfit)
    ((agreeNom_iff.1 ha).2.proof_le hE hI hW hN q hfit)

end Machine

end Forward

section Backward

universe a v

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{max a v}} {W : Type (max a v)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Env

omit [Infinite 𝔸] in
theorem Named.proof_names {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G) :
    E.names.Named G where
  frame := fun π hπ s => hN.frame π hπ (s : E.Q × Finset 𝔸).1
  move := fun π hπ s N acc s' hm =>
    ⟨hN.move π hπ (s : E.Q × Finset 𝔸).1 N acc (s' : E.Q × Finset 𝔸).1 hm.1, by
      show (s' : E.Q × Finset 𝔸).2.map π.toEmbedding =
        (s : E.Q × Finset 𝔸).2.map π.toEmbedding ∪ N.map π.toEmbedding
      rw [hm.2, Finset.map_union]⟩
  made := fun t s N acc s' ht hs hm π hπ => by
    have hπt : ∀ a ∈ (↑t : Set 𝔸), π a = a := fun a ha =>
      hπ a (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 ha)))
    have h1 := hN.made t (s : E.Q × Finset 𝔸).1 N acc (s' : E.Q × Finset 𝔸).1 ht
      (fun π hπ => congrArg Prod.fst (hs π hπ)) hm.1 π hπ
    have h2 : (s : E.Q × Finset 𝔸).2.map π.toEmbedding = (s : E.Q × Finset 𝔸).2 :=
      congrArg Prod.snd (hs π hπt)
    refine Prod.ext h1 ?_
    show (s' : E.Q × Finset 𝔸).2.map π.toEmbedding = (s' : E.Q × Finset 𝔸).2
    rw [hm.2, Finset.map_union, h2, FinPerm.map_eq_of_fixes fun a ha =>
      hπ a (Finset.mem_coe.2 (Finset.mem_union_right _ ha))]

end Env

namespace Machine

variable {M : Machine 𝔸 S W} {X : Type (max a v)} [Nominal 𝔸 X] {E : Env 𝔸 W}

theorem AExits.proof_to_names {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E D c h q B N x h' q') :
    ∀ K : Finset 𝔸, M.AExits E.names D c h (E.withNames q K) B N x h' (E.withNames q' (K ∪ N)) := by
  induction e with
  | ret D x h q =>
    intro K
    rw [Finset.union_empty]
    exact AExits.ret D x h _
  | step hj hs hj' hd _ ih => exact fun K => AExits.step (E := E.names) hj hs hj' hd (ih K)
  | @move D c h w h'' q q' q'' B N N' x acc hm hj hd hdh _ ih =>
    intro K
    have h1 := ih (K ∪ N)
    rw [Finset.union_assoc] at h1
    exact AExits.move (E := E.names) (q' := E.withNames q' (K ∪ N)) ⟨hm, rfl⟩ hj hd hdh h1

theorem AExits.proof_of_names {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {s s' : E.names.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E.names D c h s B N x h' s') :
    M.AExits E D c h (s : E.Q × Finset 𝔸).1 B N x h' (s' : E.Q × Finset 𝔸).1 ∧
      (s' : E.Q × Finset 𝔸).2 = (s : E.Q × Finset 𝔸).2 ∪ N := by
  induction e with
  | ret D x h q => exact ⟨AExits.ret D x h _, (Finset.union_empty _).symm⟩
  | step hj hs hj' hd _ ih => exact ⟨AExits.step (E := E) hj hs hj' hd ih.1, ih.2⟩
  | @move D c h w h'' q q' q'' B N N' x acc hm hj hd hdh _ ih =>
    exact ⟨AExits.move (E := E) hm.1 hj hd hdh ih.1, by rw [ih.2, hm.2, Finset.union_assoc]⟩

variable [MulAction (FinPerm 𝔸) E.Q]

theorem proof_refNom_of_le (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {s : Finset 𝔸} {c c' : FsTree 𝔸 S X} {h : W} (hc : supp c ⊆ s) (hc' : supp c' ⊆ s)
    (hh : supp h ⊆ s)
    (H : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G →
      ∀ q : E.FsQ, E.Fits h q.1 →
        Seg.Obs.Le (M.segFam E G c (h, q)) (M.segFam E G c' (h, q))) :
    M.RefNom s c.1 c'.1 h := by
  have hK : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (c : FsTree 𝔸 S X)
      (qf : E.FsQ), supp c ⊆ s → s ⊆ D → supp qf ⊆ D → segKnown D c (h, qf) ⊆ D := by
    intro E _ D c qf hc hs hq a ha
    have h1 := @hc a
    have h2 := @hh a
    have h3 := @hs a
    have h4 := @hq a
    simp only [segKnown, Finset.mem_union] at ha
    grind
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro E _ D q hs hND hq hfit N q'' o ⟨B, x, h', e, rfl⟩
    have hNn : E.names.Named D := hND.proof_names
    have hqn : Supports (↑D : Set 𝔸) (E.withNames q ∅) :=
      fun π hπ => Prod.ext (hq π hπ) (Finset.map_empty _)
    obtain ⟨qn, hqn'⟩ : ∃ qn : E.names.FsQ, qn = Env.FsQ.of (E.withNames q ∅) hqn := ⟨_, rfl⟩
    have hqnv : qn.1 = E.withNames q ∅ := by rw [hqn']; rfl
    have hqns : supp qn ⊆ D := by
      rw [hqn']
      exact Env.FsQ.supp_of_subset _ hqn
    have hKn := hK E.names D c qn hc hs hqns
    have hKn' := hK E.names D c' qn hc' hs hqns
    have e₁ := e.proof_to_names ∅
    obtain ⟨m, hm⟩ := e₁.to_marks
    have e₂ : M.AExits E.names.marks D c.1 h (E.names.withMarks qn.1 1) B N x h'
        (E.names.withMarks (E.withNames q'' (∅ ∪ N)) (1 * m)) := by
      rw [hqnv]
      exact hm 1
    obtain ⟨q₀, hq₀, hmem, hdis, -⟩ := segFam_ex_of hE hI hW hNn c (h, qn) hKn e₂
    have hfitn : E.names.Fits h qn.1 := by
      rw [hqnv]
      exact hfit
    have hmem' := (H E.names D hNn qn hfitn).1 hmem
    obtain ⟨B', N', x', h'', q₁, e', heq, hdis', -⟩ :=
      segFam_ex_run hE hI hW hNn c' (h, qn) hKn' hmem'
    have e'₁ : M.AExits E.names D c'.1 h (E.withNames q ∅) B' N' x' h'' q₁.1 := by
      have := e'.of_marks
      rw [hqnv] at this
      exact this
    obtain ⟨e'', hrec⟩ := e'₁.proof_of_names
    have hrec : (q₁.1 : E.Q × Finset 𝔸).2 = ∅ ∪ N' := hrec
    have e'' : M.AExits E D c'.1 h q B' N' x' h'' (q₁.1 : E.Q × Finset 𝔸).1 := e''
    obtain ⟨π, hπ, hπD, -, hmemπ⟩ := Res.exists_perm_of_mk_eq heq.symm D hdis' hdis
    have hx : π • x' = x := congrArg Prod.fst hπ
    have hh' : π • h'' = h' := congrArg (fun y => y.2.1) hπ
    have hq₁ : π • q₁ = q₀ := congrArg (fun y => y.2.2) hπ
    have hq₁v : π • q₁.1 = E.withNames q'' (∅ ∪ N) := (congrArg Subtype.val hq₁).trans hq₀
    have hq'' : π • (q₁.1 : E.Q × Finset 𝔸).1 = q'' := congrArg Prod.fst hq₁v
    have hN' : N'.map π.toEmbedding = N := by
      have h1 : (q₁.1 : E.Q × Finset 𝔸).2.map π.toEmbedding = ∅ ∪ N := congrArg Prod.snd hq₁v
      rw [hrec, Finset.empty_union, Finset.empty_union] at h1
      exact h1
    obtain ⟨qf, hqf⟩ : ∃ qf : E.FsQ, qf = Env.FsQ.of q hq := ⟨_, rfl⟩
    have hqfv : qf.1 = q := by rw [hqf]; rfl
    have hqfs : supp qf ⊆ D := by
      rw [hqf]
      exact Env.FsQ.supp_of_subset _ hq
    have k : AKnown E D c'.1 h q := by
      have := aKnown_plain hND c' (h, qf) (hK E D c' qf hc' hs hqfs)
      rwa [hqfv] at this
    have hBN : Disjoint (B' ∪ N') D := hdis'
    have r := ARuns.rename_of hE k hπD (Seg.disjoint_map_of_fixes hπD hBN) e''.runs
    rw [Tree.smul_ret, hx, hh', hN', hq''] at r
    refine ⟨B'.map π.toEmbedding, x, h', r.exits rfl, Res.mk_congr fun a ha => ?_⟩
    have hb : π⁻¹ a ∈ supp (x', (h'', q₁)) := by
      have h1 : a ∈ supp (π • (x', h'')) := by
        have e : π • (x', h'') = (x, h') := Prod.ext hx hh'
        rw [e]
        exact ha
      rw [mem_supp_smul] at h1
      rw [supp_prod, Finset.mem_union] at h1
      rw [supp_prod, supp_prod, Finset.mem_union, Finset.mem_union]
      tauto
    have h1 := hmemπ _ hb
    rw [FinPerm.apply_inv_self] at h1
    have h2 : a ∈ N ↔ π⁻¹ a ∈ N' := by rw [← hN', FinPerm.mem_map]
    have h3 : a ∈ B → a ∉ N := fun hB hN =>
      Finset.disjoint_left.1 e.disjoint hB (Finset.mem_union_right _ hN)
    have h4 : π⁻¹ a ∈ B' → π⁻¹ a ∉ N' := fun hB hN =>
      Finset.disjoint_left.1 e''.disjoint hB (Finset.mem_union_right _ hN)
    rw [FinPerm.mem_map]
    simp only [Finset.mem_union] at h1
    constructor
    · intro hB
      rcases h1.2 (Or.inl hB) with h5 | h5
      · exact h5
      · exact (h3 hB (h2.2 h5)).elim
    · intro hB'
      rcases h1.1 (Or.inl hB') with h5 | h5
      · exact h5
      · exact (h4 hB' (h2.1 h5)).elim
  · rintro E _ D q hs hND hq hfit q' ⟨D', t, h', r⟩
    obtain ⟨B, N, r, -⟩ := ARuns.of_reach r
    obtain ⟨qf, hqf⟩ : ∃ qf : E.FsQ, qf = Env.FsQ.of q hq := ⟨_, rfl⟩
    have hqfv : qf.1 = q := by rw [hqf]; rfl
    have hqfs : supp qf ⊆ D := by
      rw [hqf]
      exact Env.FsQ.supp_of_subset _ hq
    have hKc := hK E D c qf hc hs hqfs
    have hKc' := hK E D c' qf hc' hs hqfs
    have hfit' : E.Fits h qf.1 := by rw [hqfv]; exact hfit
    have r₀ : M.ARuns E D c.1 h qf.1 B N t h' q' := by rw [hqfv]; exact r
    have hq's : Supports (↑(D ∪ N) : Set 𝔸) q' := r.state_supports hND hq
    have hd : Res.mk N (Sum.inl (Env.FsQ.of q' hq's)) ∈ (M.segFam E D c (h, qf)).dead :=
      (segFam_dead_iff hE hI hW hND c (h, qf) hKc _).2
        ⟨B, N, t, h', Env.FsQ.of q' hq's, r₀, Or.inl rfl⟩
    have hd' := (H E D hND qf hfit').2.1 hd
    obtain ⟨B', N', t', h'', q₁, r', hd'⟩ :=
      (segFam_dead_iff hE hI hW hND c' (h, qf) hKc' _).1 hd'
    rcases hd' with heq | ⟨-, heq⟩
    · obtain ⟨π, hπ, hπD, -⟩ :=
        Res.exists_perm_of_mk_eq heq.symm D r'.names_disjoint r.names_disjoint
      rw [Sum.smul_inl] at hπ
      have hq₁ : π • q₁.1 = q' := congrArg Subtype.val (Sum.inl.inj hπ)
      have k : AKnown E D c'.1 h qf.1 := aKnown_plain hND c' (h, qf) hKc'
      have hBN : Disjoint (B' ∪ N') D := Finset.disjoint_union_left.2
        ⟨r'.disjoint.mono_right Finset.subset_union_left, r'.names_disjoint⟩
      have r'' := ARuns.rename_of hE k hπD (Seg.disjoint_map_of_fixes hπD hBN) r'
      rw [hq₁, hqfv] at r''
      exact ⟨_, _, _, r''.reach⟩
    · exact (Seg.proof_mk_inl_ne_inr heq).elim
  · rintro E _ D q hs hND hq hfit q' ⟨D', t, h', r₁, hdiv⟩
    obtain ⟨B, N, r, hD'⟩ := ARuns.of_reach r₁
    subst hD'
    obtain ⟨qf, hqf⟩ : ∃ qf : E.FsQ, qf = Env.FsQ.of q hq := ⟨_, rfl⟩
    have hqfv : qf.1 = q := by rw [hqf]; rfl
    have hqfs : supp qf ⊆ D := by
      rw [hqf]
      exact Env.FsQ.supp_of_subset _ hq
    have hKc := hK E D c qf hc hs hqfs
    have hKc' := hK E D c' qf hc' hs hqfs
    have hfit' : E.Fits h qf.1 := by rw [hqfv]; exact hfit
    have r₀ : M.ARuns E D c.1 h qf.1 B N t h' q' := by rw [hqfv]; exact r
    have hq's : Supports (↑(D ∪ N) : Set 𝔸) q' := r.state_supports hND hq
    have hd : Res.mk N (Sum.inr (Env.FsQ.of q' hq's)) ∈ (M.segFam E D c (h, qf)).dead :=
      (segFam_dead_iff hE hI hW hND c (h, qf) hKc _).2
        ⟨B, N, t, h', Env.FsQ.of q' hq's, r₀, Or.inr ⟨hdiv, rfl⟩⟩
    have hd' := (H E D hND qf hfit').2.1 hd
    obtain ⟨B', N', t', h'', q₁, r', hd'⟩ :=
      (segFam_dead_iff hE hI hW hND c' (h, qf) hKc' _).1 hd'
    rcases hd' with heq | ⟨hdiv', heq⟩
    · exact (Seg.proof_mk_inl_ne_inr heq.symm).elim
    · obtain ⟨π, hπ, hπD, -⟩ :=
        Res.exists_perm_of_mk_eq heq.symm D r'.names_disjoint r.names_disjoint
      rw [Sum.smul_inr] at hπ
      have hq₁ : π • q₁.1 = q' := congrArg Subtype.val (Sum.inr.inj hπ)
      have k : AKnown E D c'.1 h qf.1 := aKnown_plain hND c' (h, qf) hKc'
      have hBN : Disjoint (B' ∪ N') D := Finset.disjoint_union_left.2
        ⟨r'.disjoint.mono_right Finset.subset_union_left, r'.names_disjoint⟩
      have r'' := ARuns.rename_of hE k hπD (Seg.disjoint_map_of_fixes hπD hBN) r'
      have hdiv'' := hdiv'.smul hE hND hπD
      rw [Finset.map_union, Finset.map_union, FinPerm.map_eq_of_fixes hπD, hq₁] at hdiv''
      rw [hq₁, hqfv] at r''
      exact ⟨_, _, _, r''.reach, hdiv''⟩
  · rintro E _ D q hs hND hq hfit hi
    obtain ⟨qf, hqf⟩ : ∃ qf : E.FsQ, qf = Env.FsQ.of q hq := ⟨_, rfl⟩
    have hqfv : qf.1 = q := by rw [hqf]; rfl
    have hqfs : supp qf ⊆ D := by
      rw [hqf]
      exact Env.FsQ.supp_of_subset _ hq
    have hKc := hK E D c qf hc hs hqfs
    have hKc' := hK E D c' qf hc' hs hqfs
    have hfit' : E.Fits h qf.1 := by rw [hqfv]; exact hfit
    have hi₀ : M.AInfs E D c.1 h qf.1 := by rw [hqfv]; exact hi
    have h1 := (H E D hND qf hfit').2.2 ((segFam_inf_iff hE hI hW hND c (h, qf) hKc).2 hi₀)
    have h2 := (segFam_inf_iff hE hI hW hND c' (h, qf) hKc').1 h1
    rwa [hqfv] at h2

theorem proof_agreeNom_iff_segFam (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {s : Finset 𝔸} {c c' : FsTree 𝔸 S X} {h : W} (hc : supp c ⊆ s) (hc' : supp c' ⊆ s)
    (hh : supp h ⊆ s) :
    M.AgreeNom s c.1 c'.1 h ↔
      ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G →
        ∀ q : E.FsQ, E.Fits h q.1 → M.segFam E G c (h, q) = M.segFam E G c' (h, q) := by
  constructor
  · exact fun ha _ _ _ hN q hfit => ha.proof_segFam_eq hE hI hW hN q hfit
  · intro H
    refine agreeNom_iff.2 ⟨proof_refNom_of_le hE hI hW hc hc' hh fun E _ G hN q hfit => ?_,
      proof_refNom_of_le hE hI hW hc' hc hh fun E _ G hN q hfit => ?_⟩
    · rw [H E G hN q hfit]
      exact Seg.Obs.Le.refl _
    · rw [H E G hN q hfit]
      exact Seg.Obs.Le.refl _

end Machine

end Backward

end SSA
