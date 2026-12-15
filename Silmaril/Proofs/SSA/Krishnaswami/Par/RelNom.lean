module

public import Silmaril.SSA.Krishnaswami.Par.RelNom.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/RelNom.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X X' X'' Y Y' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X'] [Nominal 𝔸 X'']
  [Nominal 𝔸 Y] [Nominal 𝔸 Y']

variable {M}

section Laws

variable {ρ ρ' : Finset 𝔸 → X → X' → W → Prop} {s s' : Finset 𝔸} {c : Tree S.R X}
  {c' : Tree S.R X'} {c'' : Tree S.R X''} {h : W}

theorem RelHalf.proof_mono (hr : M.RelHalf ρ s c c' h) (hs : s ⊆ s')
    (hρ : ∀ G x x' h', ρ G x x' h' → ρ' G x x' h') : M.RelHalf ρ' s' c c' h := by
  refine ⟨fun E _ D q hsD hN hq hf B N x h' q'' e F => ?_,
    fun E _ D q hsD hN hq hf => hr.covers E D q (hs.trans hsD) hN hq hf,
    fun E _ D q hsD hN hq hf => hr.divAt E D q (hs.trans hsD) hN hq hf,
    fun E _ D q hsD hN hq hf => hr.infs E D q (hs.trans hsD) hN hq hf⟩
  obtain ⟨B', x', e', hd, hr'⟩ := hr.exits E D q (hs.trans hsD) hN hq hf B N x h' q'' e F
  exact ⟨B', x', e', hd, hρ _ _ _ _ hr'⟩

theorem RelNom.proof_mono (hr : M.RelNom ρ s c c' h) (hs : s ⊆ s')
    (hρ : ∀ G x x' h', ρ G x x' h' → ρ' G x x' h') : M.RelNom ρ' s' c c' h :=
  ⟨hr.left.proof_mono hs hρ, hr.right.proof_mono hs fun G x' x h' => hρ G x x' h'⟩

theorem RelHalf.proof_id {ρ : Finset 𝔸 → X → X → W → Prop}
    (hρ : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
      E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q →
      ∀ (B N : Finset 𝔸) (x : X) (h' : W) (q'' : E.Q), M.AExits E D c h q B N x h' q'' →
        ρ (D ∪ N ∪ B) x x h') : M.RelHalf ρ s c c h := by
  refine ⟨fun E _ D q hsD hN hq hf B N x h' q'' e F => ⟨B, x, e, ?_, ?_⟩,
    fun _ _ _ _ _ _ _ _ _ hc => hc, fun _ _ _ _ _ _ _ _ _ hd => hd,
    fun _ _ _ _ _ _ _ _ hi => hi⟩
  · rw [Finset.sdiff_self]
    exact Finset.disjoint_empty_left _
  · rw [Finset.union_self]
    exact hρ E D q hsD hN hq hf B N x h' q'' e

theorem RelNom.proof_refl {ρ : Finset 𝔸 → X → X → W → Prop}
    (hρ : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
      E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q →
      ∀ (B N : Finset 𝔸) (x : X) (h' : W) (q'' : E.Q), M.AExits E D c h q B N x h' q'' →
        ρ (D ∪ N ∪ B) x x h') : M.RelNom ρ s c c h :=
  ⟨RelHalf.proof_id hρ, RelHalf.proof_id hρ⟩

theorem RelNom.proof_symm (hr : M.RelNom ρ s c c' h) :
    M.RelNom (fun G x' x h' => ρ G x x' h') s c' c h :=
  ⟨hr.right, hr.left⟩

theorem RelHalf.proof_trans {ρ₁ : Finset 𝔸 → X → X' → W → Prop} {ρ₂ : Finset 𝔸 → X' → X'' → W → Prop}
    (h₁ : M.RelHalf ρ₁ s c c' h) (h₂ : M.RelHalf ρ₂ s c' c'' h) :
    M.RelHalf (relComp ρ₁ ρ₂) s c c'' h := by
  refine ⟨fun E _ D q hsD hN hq hf B N x h' q'' e F => ?_,
    fun E _ D q a b k f q' hc => h₂.covers E D q a b k f q' (h₁.covers E D q a b k f q' hc),
    fun E _ D q a b k f q' hd => h₂.divAt E D q a b k f q' (h₁.divAt E D q a b k f q' hd),
    fun E _ D q a b k f hi => h₂.infs E D q a b k f (h₁.infs E D q a b k f hi)⟩
  obtain ⟨B', x', e', hd', hr'⟩ := h₁.exits E D q hsD hN hq hf B N x h' q'' e F
  obtain ⟨B'', x'', e'', hd'', hr''⟩ := h₂.exits E D q hsD hN hq hf B' N x' h' q'' e' F
  refine ⟨B'', x'', e'', ?_, _, _, x', ?_, hr', hr''⟩
  · rw [Finset.disjoint_left]
    intro a ha haF
    obtain ⟨k1, k2⟩ := Finset.mem_sdiff.1 ha
    by_cases hb : a ∈ B'
    · exact Finset.disjoint_left.1 hd' (Finset.mem_sdiff.2 ⟨hb, k2⟩) haF
    · exact Finset.disjoint_left.1 hd'' (Finset.mem_sdiff.2 ⟨k1, hb⟩) haF
  · intro a ha
    simp only [Finset.mem_union] at ha ⊢
    tauto

theorem RelNom.proof_trans {ρ₁ : Finset 𝔸 → X → X' → W → Prop} {ρ₂ : Finset 𝔸 → X' → X'' → W → Prop}
    (h₁ : M.RelNom ρ₁ s c c' h) (h₂ : M.RelNom ρ₂ s c' c'' h) :
    M.RelNom (relComp ρ₁ ρ₂) s c c'' h :=
  ⟨h₁.left.proof_trans h₂.left, (h₂.right.proof_trans h₁.right).proof_mono subset_rfl
    fun G x'' x h' ⟨G₁, G₂, x', hG, r₂, r₁⟩ => ⟨G₂, G₁, x', by rwa [Finset.union_comm], r₁, r₂⟩⟩

end Laws

section Eq

variable {s : Finset 𝔸} {c c' : Tree S.R X} {h : W}

theorem RefNom.proof_relHalf (hE : M.Equivariant) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (href : M.RefNom s c c' h) : M.RelHalf (fun _ x x' _ => x = x') s c c' h := by
  refine ⟨fun E _ D q hsD hN hq hf B N x h' q'' e F => ?_, href.covers, href.divAt, href.infs⟩
  have k' : AKnown E D c' h q := ⟨hN, hc'.mono (Finset.coe_subset.2 hsD), hh.trans hsD, hq⟩
  obtain ⟨B', e', hrel, hfr⟩ := AExitsTo.exact hE k' e.disjoint F
    (href.exits E D q hsD hN hq hf N q'' _ ⟨B, x, h', e, rfl⟩)
  refine ⟨B', x, e', hfr.mono_left fun a ha => ?_, rfl⟩
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
  exact Finset.mem_sdiff.2 ⟨h1, fun hm => h2 ((hrel a hm).1 h1)⟩

theorem RelHalf.proof_refNom (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (hr : M.RelHalf (fun _ x x' _ => x = x') s c c' h) : M.RefNom s c c' h := by
  refine ⟨fun E _ D q hsD hN hq hf N q'' o ho => ?_, hr.covers, hr.divAt, hr.infs⟩
  obtain ⟨B, x, h', e, rfl⟩ := ho
  obtain ⟨B', x', e', -, rfl⟩ := hr.exits E D q hsD hN hq hf B N x h' q'' e ∅
  have k : AKnown E D c h q := ⟨hN, hc.mono (Finset.coe_subset.2 hsD), hh.trans hsD, hq⟩
  have k' : AKnown E D c' h q := ⟨hN, hc'.mono (Finset.coe_subset.2 hsD), hh.trans hsD, hq⟩
  have k₁ := e.known hI hW k
  have k₁' := e'.known hI hW k'
  have d1 := e.disjoint
  have d2 := e'.disjoint
  refine ⟨B', x, h', e', Res.mk_congr fun a ha => ?_⟩
  rw [supp_prod] at ha
  have ha1 : a ∈ D ∪ B ∪ N := (Finset.mem_union.1 ha).elim (fun h0 => k₁.supp_ret h0)
    fun h0 => k₁.part h0
  have ha2 : a ∈ D ∪ B' ∪ N := (Finset.mem_union.1 ha).elim (fun h0 => k₁'.supp_ret h0)
    fun h0 => k₁'.part h0
  simp only [Finset.disjoint_left, Finset.mem_union] at d1 d2 ha1 ha2
  constructor
  · intro hB
    have := d1 hB
    tauto
  · intro hB
    have := d2 hB
    tauto

theorem proof_agreeNom_iff_relNom (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s) :
    M.AgreeNom s c c' h ↔ M.RelNom (fun _ x x' _ => x = x') s c c' h :=
  ⟨fun hag => ⟨(agreeNom_iff.1 hag).1.proof_relHalf hE hc' hh,
      ((agreeNom_iff.1 hag).2.proof_relHalf hE hc hh).proof_mono subset_rfl fun _ _ _ _ e => e.symm⟩,
    fun hr => agreeNom_iff.2 ⟨hr.left.proof_refNom hI hW hc hc' hh,
      (hr.right.proof_mono subset_rfl fun _ _ _ _ e => e.symm).proof_refNom hI hW hc' hc hh⟩⟩

end Eq

section Ret

variable {E : Env 𝔸 W}

theorem AExits.proof_ret_swap {D : Finset 𝔸} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸} {z z₁ : X}
    (z' : X') (r : M.AExits E D (Tree.ret z : Tree S.R X) h q B N z₁ h' q'') :
    M.AExits E D (Tree.ret z' : Tree S.R X') h q ∅ N z' h' q'' := by
  generalize ht : (Tree.ret z : Tree S.R X) = t at r
  induction r with
  | ret D x h q => exact AExits.ret D z' h q
  | step _ hs _ _ _ _ =>
    subst ht
    exact (M.not_step_ret hs).elim
  | move hm hj hd hdh _ ih => exact AExits.move hm hj hd hdh (ih ht)

theorem RelHalf.proof_ret {ρ : Finset 𝔸 → X → X' → W → Prop} {s : Finset 𝔸} {x : X} {x' : X'} {h : W}
    (hρ : ∀ G, s ⊆ G → ρ G x x' h) :
    M.RelHalf ρ s (Tree.ret x : Tree S.R X) (Tree.ret x' : Tree S.R X') h := by
  refine ⟨fun E _ D q hsD hN hq hf B N x₁ h' q'' e F => ?_,
    fun E _ D q _ _ _ _ q' hc => ?_, fun E _ D q _ _ _ _ q' hd => ?_,
    fun E _ D q _ _ _ _ hi => (asys_ret x (Tree.ret x' : Tree S.R X')).inf ⟨rfl, rfl⟩ hi⟩
  rotate_left
  · obtain ⟨D', c₁, h₁, r⟩ := hc
    obtain ⟨v, hv, -, rfl⟩ := (asys_ret x (Tree.ret x' : Tree S.R X')).reach ⟨rfl, rfl⟩ r
    exact ⟨_, _, _, hv⟩
  · obtain ⟨B, N, c₁, h₁, r, hdiv⟩ := aDivAt_iff.1 hd
    obtain ⟨rfl, -, -⟩ := r.of_ret
    exact (ADiv.not_ret hdiv).elim
  obtain ⟨rfl, rfl, rfl⟩ := e.of_ret
  refine ⟨∅, x', e.proof_ret_swap x', ?_, hρ _ ?_⟩
  · rw [Finset.empty_sdiff]
    exact Finset.disjoint_empty_left _
  · exact hsD.trans (Finset.subset_union_left.trans Finset.subset_union_left)

theorem RelNom.proof_ret {ρ : Finset 𝔸 → X → X' → W → Prop} {s : Finset 𝔸} {x : X} {x' : X'} {h : W}
    (hρ : ∀ G, s ⊆ G → ρ G x x' h) :
    M.RelNom ρ s (Tree.ret x : Tree S.R X) (Tree.ret x' : Tree S.R X') h :=
  ⟨RelHalf.proof_ret hρ, RelHalf.proof_ret hρ⟩

end Ret

section Bind

variable {ρ : Finset 𝔸 → X → X' → W → Prop} {σ : Finset 𝔸 → Y → Y' → W → Prop} {s : Finset 𝔸}
  {c : Tree S.R X} {c' : Tree S.R X'} {d : X → Tree S.R Y} {d' : X' → Tree S.R Y'} {h : W}

omit [Infinite 𝔸] in
private theorem bind_disj₁ {D N₁ B₁ B₁' B₂ N₂ F : Finset 𝔸}
    (d1 : Disjoint B₂ (D ∪ B₁ ∪ N₁ ∪ N₂)) (d2 : Disjoint N₂ (D ∪ B₁ ∪ N₁))
    (hfr : Disjoint (B₁' \ B₁) (F ∪ B₂ ∪ N₂)) : Disjoint (B₂ ∪ N₂) (D ∪ N₁ ∪ (B₁ ∪ B₁')) := by
  simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_sdiff] at d1 d2 hfr ⊢
  intro a ha
  have := @d1 a
  have := @d2 a
  have := @hfr a
  tauto

omit [Infinite 𝔸] in
private theorem bind_disj₂ {D N₁ B₁ B₁' B₂' N₂ : Finset 𝔸}
    (d3 : Disjoint B₂' (D ∪ N₁ ∪ (B₁ ∪ B₁') ∪ N₂)) (d4 : Disjoint N₂ (D ∪ N₁ ∪ (B₁ ∪ B₁'))) :
    Disjoint (B₂' ∪ N₂) (D ∪ B₁' ∪ N₁) := by
  simp only [Finset.disjoint_left, Finset.mem_union] at d3 d4 ⊢
  intro a ha
  have := @d3 a
  have := @d4 a
  tauto

omit [Infinite 𝔸] in
private theorem bind_disj₃ {B₁ B₁' B₂ B₂' N₂ F : Finset 𝔸}
    (h1 : Disjoint (B₁' \ B₁) (F ∪ B₂ ∪ N₂)) (h2 : Disjoint (B₂' \ B₂) F) :
    Disjoint ((B₁' ∪ B₂') \ (B₁ ∪ B₂)) F := by
  simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_sdiff] at h1 h2 ⊢
  intro a ha
  have := @h1 a
  have := @h2 a
  tauto

omit [Infinite 𝔸] in
private theorem bind_eq {D N₁ N₂ B₁ B₁' B₂ B₂' : Finset 𝔸} :
    D ∪ (N₁ ∪ N₂) ∪ (B₁ ∪ B₂ ∪ (B₁' ∪ B₂')) = D ∪ N₁ ∪ (B₁ ∪ B₁') ∪ N₂ ∪ (B₂ ∪ B₂') := by
  ext a
  simp only [Finset.mem_union]
  tauto

omit [Infinite 𝔸] in
private theorem bind_sub₀ {D N₁ B₁ B₁' : Finset 𝔸} : D ∪ B₁ ∪ N₁ ⊆ D ∪ N₁ ∪ (B₁ ∪ B₁') := by
  intro a ha
  simp only [Finset.mem_union] at ha ⊢
  tauto

omit [Infinite 𝔸] in
private theorem bind_sub₁ {D N₁ B₁ T : Finset 𝔸} (hT : T ⊆ D ∪ B₁ ∪ N₁) :
    D ∪ N₁ ∪ T ⊆ D ∪ B₁ ∪ N₁ := by
  intro a ha
  have := @hT a
  simp only [Finset.mem_union] at ha this ⊢
  tauto

omit [Infinite 𝔸] in
private theorem bind_sub₂ {D N₁ B₁ B₁' T : Finset 𝔸} (hT : T ⊆ D ∪ B₁ ∪ N₁) :
    D ∪ N₁ ∪ T ⊆ D ∪ N₁ ∪ (B₁ ∪ B₁') := by
  intro a ha
  have := @hT a
  simp only [Finset.mem_union] at ha this ⊢
  tauto

omit [Infinite 𝔸] in
private theorem bind_sub₃ {D N₁ B₁ B₁' T : Finset 𝔸} (hT : T ⊆ D ∪ B₁' ∪ N₁) :
    D ∪ N₁ ∪ T ⊆ D ∪ N₁ ∪ (B₁ ∪ B₁') := by
  intro a ha
  have := @hT a
  simp only [Finset.mem_union] at ha this ⊢
  tauto

omit [Infinite 𝔸] in
private theorem bind_sub₄ {D N₁ B₁' T : Finset 𝔸} (hT : T ⊆ D ∪ B₁' ∪ N₁) :
    D ∪ N₁ ∪ T ⊆ D ∪ B₁' ∪ N₁ := by
  intro a ha
  have := @hT a
  simp only [Finset.mem_union] at ha this ⊢
  tauto

omit [Infinite 𝔸] in
private theorem bind_sub₅ {D N₁ B₁ B₁' : Finset 𝔸} : D ∪ B₁' ∪ N₁ ⊆ D ∪ N₁ ∪ (B₁ ∪ B₁') := by
  intro a ha
  simp only [Finset.mem_union] at ha ⊢
  tauto

omit [Infinite 𝔸] in
private theorem bind_sub₆ {D N₁ N₂ B₁ B₁' B₂ : Finset 𝔸} :
    D ∪ (B₁' ∪ B₂) ∪ (N₁ ∪ N₂) ⊆ D ∪ N₁ ∪ (B₁ ∪ B₁') ∪ B₂ ∪ N₂ := by
  intro a ha
  simp only [Finset.mem_union] at ha ⊢
  tauto

omit [Infinite 𝔸] in
private theorem bind_sub₇ {D N₁ N₂ B₁ B₂ T : Finset 𝔸} (hT : T ⊆ D ∪ B₁ ∪ N₁) :
    D ∪ N₁ ∪ T ∪ B₂ ∪ N₂ ⊆ D ∪ (B₁ ∪ B₂) ∪ (N₁ ∪ N₂) := by
  intro a ha
  have := @hT a
  simp only [Finset.mem_union] at ha this ⊢
  tauto

omit [Infinite 𝔸] in
private theorem bind_sub₈ {D N₁ N₂ B₁ B₁' B₂ T : Finset 𝔸} (hT : T ⊆ D ∪ B₁ ∪ N₁) :
    D ∪ N₁ ∪ T ∪ B₂ ∪ N₂ ⊆ D ∪ N₁ ∪ (B₁ ∪ B₁') ∪ B₂ ∪ N₂ := by
  intro a ha
  have := @hT a
  simp only [Finset.mem_union] at ha this ⊢
  tauto

omit [Infinite 𝔸] in
private theorem bind_sub₉ {D N B B₁ T : Finset 𝔸} (hT : T ⊆ D ∪ (B ∪ B₁) ∪ N) :
    D ∪ N ∪ T ⊆ D ∪ B ∪ N ∪ B₁ := by
  intro a ha
  have := @hT a
  simp only [Finset.mem_union] at ha this ⊢
  tauto

theorem RelHalf.proof_bind_aux (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (hd : FunSupports (↑s : Set 𝔸) d) (hd' : FunSupports (↑s : Set 𝔸) d')
    (hcc : M.RelHalf ρ s c c' h)
    (hdd : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
      E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q →
      ∀ (B N : Finset 𝔸) (x : X) (h₁ : W) (q₁ : E.Q) (B' : Finset 𝔸) (x' : X'),
        M.AExits E D c h q B N x h₁ q₁ → M.AExits E D c' h q B' N x' h₁ q₁ →
        ρ (D ∪ N ∪ (B ∪ B')) x x' h₁ → M.RelHalf σ (D ∪ N ∪ (B ∪ B')) (d x) (d' x') h₁)
    (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (hsD : s ⊆ D)
    (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q) :
    (∀ (B N : Finset 𝔸) (y : Y) (h₂ : W) (q₂ : E.Q),
      M.AExits E D (Tree.bind c d) h q B N y h₂ q₂ →
      ∀ F : Finset 𝔸, ∃ (B' : Finset 𝔸) (y' : Y'),
        M.AExits E D (Tree.bind c' d') h q B' N y' h₂ q₂ ∧ Disjoint (B' \ B) F ∧
          σ (D ∪ N ∪ (B ∪ B')) y y' h₂) ∧
    (∀ q' : E.Q, M.ACovers E D (Tree.bind c d) h q q' →
      M.ACovers E D (Tree.bind c' d') h q q') ∧
    (∀ q' : E.Q, M.ADivAt E D (Tree.bind c d) h q q' →
      M.ADivAt E D (Tree.bind c' d') h q q') ∧
    (M.AInfs E D (Tree.bind c d) h q → M.AInfs E D (Tree.bind c' d') h q) := by
  have kn : AKnown E D c h q := ⟨hN, hc.mono (Finset.coe_subset.2 hsD), hh.trans hsD, hq⟩
  have kn' : AKnown E D c' h q := ⟨hN, hc'.mono (Finset.coe_subset.2 hsD), hh.trans hsD, hq⟩
  -- what an exit of `c` gives
  have key : ∀ {B₁ N₁ : Finset 𝔸} {x : X} {h₁ : W} {q₁ : E.Q} (F : Finset 𝔸),
      M.AExits E D c h q B₁ N₁ x h₁ q₁ →
      ∃ (B₁' : Finset 𝔸) (x' : X'), M.AExits E D c' h q B₁' N₁ x' h₁ q₁ ∧
        Disjoint (B₁' \ B₁) F ∧ E.Named (D ∪ N₁ ∪ (B₁ ∪ B₁')) ∧
        Supports (↑(D ∪ N₁ ∪ (B₁ ∪ B₁')) : Set 𝔸) q₁ ∧ E.Fits h₁ q₁ ∧
        M.RelHalf σ (D ∪ N₁ ∪ (B₁ ∪ B₁')) (d x) (d' x') h₁ := by
    intro B₁ N₁ x h₁ q₁ F e₁
    obtain ⟨B₁', x', e₁', hfr, hρ⟩ := hcc.exits E D q hsD hN hq hf B₁ N₁ x h₁ q₁ e₁ F
    have k₁ := e₁.known hI hW kn
    have hG : D ∪ B₁ ∪ N₁ ⊆ D ∪ N₁ ∪ (B₁ ∪ B₁') := bind_sub₀
    exact ⟨B₁', x', e₁', hfr, k₁.env.mono hG, k₁.state.mono (Finset.coe_subset.2 hG),
      e₁.fits hf, hdd E D q hsD hN hq hf B₁ N₁ x h₁ q₁ B₁' x' e₁ e₁' hρ⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B N y h₂ q₂ e F
    obtain ⟨B₁, N₁, x, h₁, q₁, B₂, N₂, e₁, e₂, rfl, rfl⟩ := e.of_bind hI hW rfl kn
    obtain ⟨B₁', x', e₁', hfr₁, hN₁, hq₁, hf₁, hσ⟩ := key (F ∪ B₂ ∪ N₂) e₁
    have d1 := e₂.disjoint
    have d2 := e₂.names_disjoint
    have e₂G : M.AExits E (D ∪ N₁ ∪ (B₁ ∪ B₁')) (d x) h₁ q₁ B₂ N₂ y h₂ q₂ := by
      exact e₂.change (bind_disj₁ d1 d2 hfr₁)
    obtain ⟨B₂', y', e₂', hfr₂, hr⟩ :=
      hσ.exits E _ q₁ subset_rfl hN₁ hq₁ hf₁ B₂ N₂ y h₂ q₂ e₂G F
    have d3 := e₂'.disjoint
    have d4 := e₂'.names_disjoint
    have e₂'' : M.AExits E (D ∪ B₁' ∪ N₁) (d' x') h₁ q₁ B₂' N₂ y' h₂ q₂ := by
      exact e₂'.change (bind_disj₂ d3 d4)
    refine ⟨B₁' ∪ B₂', y', e₁'.bind hd' hsD e₂'', bind_disj₃ hfr₁ hfr₂, ?_⟩
    · rw [bind_eq]
      exact hr
  · intro q' hcv
    obtain ⟨B, N, t', h', r⟩ := aCovers_iff.1 hcv
    rcases r.of_bind hI hW rfl kn with
      ⟨c₁, r₁, rfl⟩ | ⟨B₁, N₁, x, h₁, q₁, B₂, N₂, e₁, r₂, rfl, rfl⟩
    · obtain ⟨B', N', c₁', h₁', r'⟩ :=
        aCovers_iff.1 (hcc.covers E D q hsD hN hq hf q' r₁.covers)
      exact (r'.bind_left hd' hsD).covers
    · obtain ⟨B₁', x', e₁', hfr₁, hN₁, hq₁, hf₁, hσ⟩ := key (∅ ∪ B₂ ∪ N₂) e₁
      have r₂G := r₂.change (bind_disj₁ r₂.disjoint r₂.names_disjoint hfr₁)
      obtain ⟨B₂', N₂', t'', h'', r₂'⟩ :=
        aCovers_iff.1 (hσ.covers E _ q₁ subset_rfl hN₁ hq₁ hf₁ q' r₂G.covers)
      exact (e₁'.bind_runs hd' hsD (r₂'.anti bind_sub₅)).covers
  · intro q' hdv
    obtain ⟨B, N, t', h', r, hdiv⟩ := aDivAt_iff.1 hdv
    rcases r.of_bind hI hW rfl kn with
      ⟨c₁, r₁, rfl⟩ | ⟨B₁, N₁, x, h₁, q₁, B₂, N₂, e₁, r₂, rfl, rfl⟩
    · rcases ADiv.of_bind hI hW (r₁.known hI hW kn) hdiv with h1 | ⟨B₁, x, h₁, e₁, hd₁⟩
      · obtain ⟨B', N', c₁', h₁', r', hd''⟩ :=
          aDivAt_iff.1 (hcc.divAt E D q hsD hN hq hf q' (r₁.divAt h1))
        exact (r'.bind_left hd' hsD).divAt (ADiv.bind_left hd'
          (hsD.trans (Finset.subset_union_left.trans Finset.subset_union_left)) hd'')
      · have e := (r₁.trans e₁.of_still.runs).exits rfl
        rw [Finset.union_empty] at e
        obtain ⟨B₁', x', e₁', -, hN₁, hq₁, hf₁, hσ⟩ := key ∅ e
        obtain ⟨kx, hsub⟩ := e.known_next hI hW hd kn hsD
        have hd₂ : M.ADiv E (D ∪ N ∪ (B ∪ B₁ ∪ B₁')) (d x) h₁ q' :=
          ADiv.change hE hI hW kx (bind_sub₉ hsub) (bind_sub₂ hsub) hd₁
        obtain ⟨B₂', N₂', t'', h'', r₂', hd₃⟩ :=
          aDivAt_iff.1 (hσ.divAt E _ q' subset_rfl hN₁ hq₁ hf₁ q' hd₂.divAt)
        exact (e₁'.bind_runs hd' hsD (r₂'.anti bind_sub₅)).divAt (hd₃.anti bind_sub₆)
    · obtain ⟨B₁', x', e₁', hfr₁, hN₁, hq₁, hf₁, hσ⟩ := key (∅ ∪ B₂ ∪ N₂) e₁
      obtain ⟨kx, hsub⟩ := e₁.known_next hI hW hd kn hsD
      have r₂G := r₂.change (bind_disj₁ r₂.disjoint r₂.names_disjoint hfr₁)
      have hdG : M.ADiv E (D ∪ N₁ ∪ (B₁ ∪ B₁') ∪ B₂ ∪ N₂) t' h' q' :=
        ADiv.change hE hI hW (r₂.known hI hW kx) (bind_sub₇ hsub) (bind_sub₈ hsub) hdiv
      obtain ⟨B₂', N₂', t'', h'', r₂', hd₃⟩ :=
        aDivAt_iff.1 (hσ.divAt E _ q₁ subset_rfl hN₁ hq₁ hf₁ q' (r₂G.divAt hdG))
      exact (e₁'.bind_runs hd' hsD (r₂'.anti bind_sub₅)).divAt (hd₃.anti bind_sub₆)
  · intro hi
    rcases AInfs.of_bind hI hW kn hi with h1 | ⟨B₁, N₁, x, h₁, q₁, e₁, hi₁⟩
    · exact AInfs.bind_left hd' hsD (hcc.infs E D q hsD hN hq hf h1)
    · obtain ⟨B₁', x', e₁', -, hN₁, hq₁, hf₁, hσ⟩ := key ∅ e₁
      obtain ⟨kx, hsub⟩ := e₁.known_next hI hW hd kn hsD
      obtain ⟨kx', hsub'⟩ := e₁'.known_next hI hW hd' kn' hsD
      have hi₂ : M.AInfs E (D ∪ N₁ ∪ (B₁ ∪ B₁')) (d x) h₁ q₁ :=
        AInfs.change hE hI hW kx (bind_sub₁ hsub) (bind_sub₂ hsub) hi₁
      have hi₃ := hσ.infs E _ q₁ subset_rfl hN₁ hq₁ hf₁ hi₂
      exact (e₁'.bind_ret hd' hsD).infs
        (AInfs.change hE hI hW kx' (bind_sub₃ hsub') (bind_sub₄ hsub') hi₃)

theorem RelHalf.proof_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (hd : FunSupports (↑s : Set 𝔸) d) (hd' : FunSupports (↑s : Set 𝔸) d')
    (hcc : M.RelHalf ρ s c c' h)
    (hdd : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
      E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q →
      ∀ (B N : Finset 𝔸) (x : X) (h₁ : W) (q₁ : E.Q) (B' : Finset 𝔸) (x' : X'),
        M.AExits E D c h q B N x h₁ q₁ → M.AExits E D c' h q B' N x' h₁ q₁ →
        ρ (D ∪ N ∪ (B ∪ B')) x x' h₁ → M.RelHalf σ (D ∪ N ∪ (B ∪ B')) (d x) (d' x') h₁) :
    M.RelHalf σ s (Tree.bind c d) (Tree.bind c' d') h :=
  ⟨fun E _ D q hsD hN hq hf =>
      (RelHalf.proof_bind_aux hE hI hW hc hc' hh hd hd' hcc hdd E D q hsD hN hq hf).1,
    fun E _ D q hsD hN hq hf =>
      (RelHalf.proof_bind_aux hE hI hW hc hc' hh hd hd' hcc hdd E D q hsD hN hq hf).2.1,
    fun E _ D q hsD hN hq hf =>
      (RelHalf.proof_bind_aux hE hI hW hc hc' hh hd hd' hcc hdd E D q hsD hN hq hf).2.2.1,
    fun E _ D q hsD hN hq hf =>
      (RelHalf.proof_bind_aux hE hI hW hc hc' hh hd hd' hcc hdd E D q hsD hN hq hf).2.2.2⟩

theorem RelNom.proof_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (hd : FunSupports (↑s : Set 𝔸) d) (hd' : FunSupports (↑s : Set 𝔸) d')
    (hcc : M.RelNom ρ s c c' h)
    (hdd : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
      E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q →
      ∀ (B N : Finset 𝔸) (x : X) (h₁ : W) (q₁ : E.Q) (B' : Finset 𝔸) (x' : X'),
        M.AExits E D c h q B N x h₁ q₁ → M.AExits E D c' h q B' N x' h₁ q₁ →
        ρ (D ∪ N ∪ (B ∪ B')) x x' h₁ → M.RelNom σ (D ∪ N ∪ (B ∪ B')) (d x) (d' x') h₁) :
    M.RelNom σ s (Tree.bind c d) (Tree.bind c' d') h :=
  ⟨RelHalf.proof_bind hE hI hW hc hc' hh hd hd' hcc.left
      fun E _ D q a b k f B N x h₁ q₁ B' x' e e' r =>
        (hdd E D q a b k f B N x h₁ q₁ B' x' e e' r).left,
    RelHalf.proof_bind hE hI hW hc' hc hh hd' hd hcc.right
      fun E _ D q a b k f B' N x' h₁ q₁ B x e' e r => by
        have := (hdd E D q a b k f B N x h₁ q₁ B' x' e e'
          (by rwa [Finset.union_comm B B'])).right
        rwa [Finset.union_comm B B'] at this⟩

end Bind

section Unbind

variable {ρ : Finset 𝔸 → Y → Y' → W → Prop} {s : Finset 𝔸} {c : Tree S.R X} {c' : Tree S.R X'}
  {φ : X → Y} {φ' : X' → Y'} {h : W}

theorem RelNom.proof_of_bind_ret (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (hφ : FunSupports (↑s : Set 𝔸) fun x => (Tree.ret (φ x) : Tree S.R Y))
    (hφ' : FunSupports (↑s : Set 𝔸) fun x => (Tree.ret (φ' x) : Tree S.R Y'))
    (hr : M.RelNom ρ s (Tree.bind c fun x => Tree.ret (φ x)) (Tree.bind c' fun x => Tree.ret (φ' x))
      h) :
    M.RelNom (fun _ x x' h' => ∃ G, ρ G (φ x) (φ' x') h') s c c' h := by
  have hret : ∀ {Z : Type u} [Nominal 𝔸 Z], FunSupports (↑s : Set 𝔸) (Tree.ret : Z → Tree S.R Z) :=
    fun π _ x => Tree.smul_ret π x
  -- a tree, and the tree with a function of its results
  have Q : M.RelNom (fun _ x y _ => y = φ x) s c (Tree.bind c fun x => Tree.ret (φ x)) h := by
    have := RelNom.proof_bind (ρ := fun _ x x' _ => x = x') (σ := fun _ x y _ => y = φ x)
      (d := Tree.ret) (d' := fun x => Tree.ret (φ x)) hE hI hW hc hc hh hret hφ
      (RelNom.proof_refl fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl) (by
        intro E _ D₂ q _ _ _ _ B N x h₁ q₁ B' x' _ _ e
        subst e
        exact RelNom.proof_ret fun _ _ => rfl)
    rwa [Tree.bind_ret] at this
  have Q' : M.RelNom (fun _ x y _ => y = φ' x) s c' (Tree.bind c' fun x => Tree.ret (φ' x)) h := by
    have := RelNom.proof_bind (ρ := fun _ x x' _ => x = x') (σ := fun _ x y _ => y = φ' x)
      (d := Tree.ret) (d' := fun x => Tree.ret (φ' x)) hE hI hW hc' hc' hh hret hφ'
      (RelNom.proof_refl fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl) (by
        intro E _ D₂ q _ _ _ _ B N x h₁ q₁ B' x' _ _ e
        subst e
        exact RelNom.proof_ret fun _ _ => rfl)
    rwa [Tree.bind_ret] at this
  refine ((Q.proof_trans hr).proof_trans Q'.proof_symm).proof_mono subset_rfl ?_
  rintro G x x' h' ⟨G₁, G₂, y', -, ⟨G₃, G₄, y, -, r1, r2⟩, r3⟩
  have e1 : y = φ x := r1
  have e3 : y' = φ' x' := r3
  rw [e1, e3] at r2
  exact ⟨G₄, r2⟩

end Unbind

end Machine

end SSA
