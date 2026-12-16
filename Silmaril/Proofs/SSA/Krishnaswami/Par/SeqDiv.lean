module

public import Silmaril.SSA.Krishnaswami.Par.SeqDiv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/SeqDiv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

theorem proof_exists_step {a : S.Act} {κ : S.R a → Tree S.R X} {w : W} {s : Finset 𝔸}
    {O : Set (Res 𝔸 (S.Ret a.kind × W))} (hs : Supports (↑s : Set 𝔸) (Tree.node a κ))
    (hstep : M.step a w = some O) (hne : O.Nonempty) :
    ∃ B c' w', M.Step (Tree.node a κ) w B c' w' := by
  obtain ⟨o, ho⟩ := hne
  obtain ⟨B, ⟨b, w'⟩, rfl, hd⟩ := Res.exists_rep_disjoint o (s ∪ supp w)
  rw [← Res.mk_inter_supp] at ho
  exact ⟨B ∩ supp (b, w'), κ b, w', a, κ, O, b, rfl, hstep, ho, Finset.inter_subset_right,
    ⟨s, hs, (hd.mono_right Finset.subset_union_left).mono_left Finset.inter_subset_left⟩,
    (hd.mono_right Finset.subset_union_right).mono_left Finset.inter_subset_left, rfl⟩

theorem LocalInv.proof_exits_or_diverges (hI : M.NoInvent) {L : Tree S.R X → W → Prop}
    (hL : M.LocalInv L) (hnb : M.Unblocked L) {c : Tree S.R X} {h g w : W} {s : Finset 𝔸}
    (hc : L c h) (hj : Join h g w) (hs : Supports (↑s : Set 𝔸) c) :
    (∃ B x w', M.Exits c w B x w') ∨ M.Diverges c w := by
  by_contra hcon
  rw [not_or] at hcon
  refine hcon.2 ⟨fun c w => (∃ h, L c h ∧ Join h g w) ∧
    (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c) ∧ ¬ ∃ B x w', M.Exits c w B x w',
    ⟨⟨h, hc, hj⟩, ⟨s, hs⟩, hcon.1⟩, ?_⟩
  rintro c w ⟨⟨h, hc, hj⟩, ⟨s, hs⟩, hne⟩
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact Or.inl rfl
  · exact (hne ⟨∅, x, w, Exits.ret x w⟩).elim
  · cases hst : M.step a w with
    | none => exact (hL.safe hc hj rfl hst).elim
    | some O =>
      obtain ⟨B, c', w', hstep⟩ := proof_exists_step hs hst (hnb hc hj rfl hst)
      obtain ⟨h', hj', hc'⟩ := hL.frame hc hj hstep
      refine Or.inr ⟨B, c', w', hstep, ⟨h', hc', hj'⟩, ⟨_, (hstep.supports hI hs).1⟩, ?_⟩
      rintro ⟨B', x, w'', he⟩
      exact hne ⟨B ∪ B', x, w'', Exits.step hstep he⟩

theorem PersInv.proof_diverges_after (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) {c₁ : Tree S.R X} {e₂ : Tree S.R Y} {h₁ h₂ u r₁ v v₂ : W}
    (hc₁ : J c₁ h₁) (hc₂ : L e₂ h₂) (hu : Join h₂ u r₁) (hv : Join h₁ r₁ v)
    {s₁ D B₂ : Finset 𝔸} (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hD : s₁ ∪ supp v ⊆ D) {y : Y}
    (he : M.ExitsD D e₂ v B₂ y v₂) (hdiv : M.Diverges c₁ v) : M.Diverges c₁ v₂ := by
  obtain ⟨g, hg, hgv⟩ := join_swap hu hv
  obtain ⟨h₂', hgv₂⟩ := hL.exits_frame he.exits hc₂ hgv
  obtain ⟨r₁', hu', hv₂⟩ := join_swap hg hgv₂
  have hB₂D := he.disjoint
  have husub : supp (𝔸 := 𝔸) u ⊆ D := by
    intro a ha
    refine hD (Finset.mem_union_right _ ?_)
    rw [hW _ _ _ hv, hW _ _ _ hu]
    simp [ha]
  -- a part that fits the first frame and that the names of the run avoid fits the last
  have fits : ∀ x y : W, Join x r₁ y → Disjoint B₂ (supp x) → ∃ y', Join x r₁' y' := by
    intro x y hy hdx
    obtain ⟨rx, hrx, hy₂⟩ := join_swap hu hy
    have hdrx : Disjoint B₂ (supp rx) := by
      rw [hW _ _ _ hrx, Finset.disjoint_union_right]
      exact ⟨hdx, hB₂D.mono_right husub⟩
    obtain ⟨h', y', hj1, hj2, -⟩ := hL.exitsD_move he hc₂ hgv hy₂ hdrx
    have e : h' = h₂' := join_cancel hj1 hgv₂
    rw [e] at hj2
    obtain ⟨r, hr, hxr⟩ := join_swap hrx hj2
    rw [join_func hr hu'] at hxr
    exact ⟨y', hxr⟩
  have hsr : supp (𝔸 := 𝔸) r₁' ⊆ supp v₂ := by
    rw [hW _ _ _ hv₂]; exact Finset.subset_union_right
  have hdD := hdiv.divD hE hI hs₁ (D ∪ B₂ ∪ supp v₂)
  refine ⟨fun c x => ∃ (hi w : W) (Dt si : Finset 𝔸), J c hi ∧ Join hi r₁ w ∧ Join hi r₁' x ∧
      M.DivD Dt c w ∧ B₂ ∪ supp r₁' ⊆ Dt ∧ Supports (↑si : Set 𝔸) c ∧
        Disjoint B₂ (si ∪ supp w),
    ⟨h₁, v, _, s₁, hc₁, hv, hv₂, hdD, ?_, hs₁, hB₂D.mono_right hD⟩, ?_⟩
  · intro a ha
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (hsr h)
  rintro c x ⟨hi, w, Dt, si, hc, hjw, hjx, hd, hsub, hsi, hdis⟩
  rcases hd.unfold with h0 | ⟨B, c', w', hs, hBD, hd'⟩
  · exact Or.inl h0
  obtain ⟨hi', hjw', hc'⟩ := hJ.frame hc hjw hs
  obtain ⟨hsi', hsw'⟩ := hs.supports hI hsi
  have hdis' : Disjoint B₂ (si ∪ supp w ∪ B) := by
    rw [Finset.disjoint_union_right]
    exact ⟨hdis, (hBD.mono_right (Finset.subset_union_left.trans hsub)).symm⟩
  have hhi' : supp (𝔸 := 𝔸) hi' ⊆ si ∪ supp w ∪ B := by
    intro a ha
    refine hsw' ?_
    rw [hW _ _ _ hjw']
    exact Finset.mem_union_left _ ha
  obtain ⟨x', hjx'⟩ := fits hi' w' hjw' (hdis'.mono_right hhi')
  have hstep := hJ.move hc hjw hs hjw' hjx hjx'
    (hBD.mono_right (Finset.subset_union_right.trans hsub))
  refine Or.inr ⟨B, c', x', hstep, hi', w', Dt ∪ B, si ∪ supp w ∪ B, hc', hjw', hjx', hd',
    hsub.trans Finset.subset_union_left, hsi', ?_⟩
  rw [Finset.disjoint_union_right]
  exact ⟨hdis', hdis'.mono_right hsw'⟩

theorem ReachesD.proof_diverges_bind {sd : Finset 𝔸} {d : X → Tree S.R Y}
    (hd : FunSupports (↑sd : Set 𝔸) d) {D : Finset 𝔸} {c c' : Tree S.R X} {w w' : W}
    {B : Finset 𝔸} (h : M.ReachesD D c w B c' w') :
    sd ⊆ D → M.Diverges (Tree.bind c' d) w' → M.Diverges (Tree.bind c d) w := by
  induction h with
  | refl D c w => exact fun _ h' => h'
  | step hs hdis _ ih =>
    intro hD h'
    exact Diverges.step (hs.bind hd (hdis.mono_right hD))
      (ih (hD.trans Finset.subset_union_left) h')

theorem ExitsD.proof_reachesD {D : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsD D c w B x w') : M.ReachesD D c w B (Tree.ret x) w' := by
  induction h with
  | ret D x w => exact ReachesD.refl D _ w
  | step hs hd _ ih => exact ReachesD.step hs hd ih

theorem proof_not_divD_ret {D : Finset 𝔸} {x : X} {w : W} :
    ¬ M.DivD D (Tree.ret x : Tree S.R X) w := by
  intro h
  rcases h.unfold with h0 | ⟨B, c', w', hs, -, -⟩
  · exact Tree.bot_ne_ret x h0.symm
  · exact M.not_step_ret hs

theorem proof_funSupports_pairRet (y : Y) :
    FunSupports (↑(supp (𝔸 := 𝔸) y) : Set 𝔸)
      fun x : X => (Tree.ret (x, y) : Tree S.R (X × Y)) := by
  intro π hπ x
  rw [Tree.smul_ret]
  show Tree.ret (π • x, π • y) = _
  rw [smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 ha)]

theorem proof_funSupports_retPair (x : X) :
    FunSupports (↑(supp (𝔸 := 𝔸) x) : Set 𝔸)
      fun y : Y => (Tree.ret (x, y) : Tree S.R (X × Y)) := by
  intro π hπ y
  rw [Tree.smul_ret]
  show Tree.ret (π • x, π • y) = _
  rw [smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 ha)]

omit [Infinite 𝔸] in
theorem proof_funSupports_seqImage' {D : Finset 𝔸} {c₂ : Tree S.R Y}
    (hs : Supports (↑D : Set 𝔸) c₂) :
    FunSupports (↑D : Set 𝔸)
      fun x : X => c₂.bind fun y => (Tree.ret (x, y) : Tree S.R (X × Y)) := by
  intro π hπ x
  rw [Tree.smul_bind, hs π hπ]
  congr 1
  funext y
  rw [Tree.smul_ret]
  show Tree.ret (π • x, π • π⁻¹ • y) = _
  rw [smul_inv_smul]

omit [Infinite 𝔸] in
theorem proof_funSupports_seqImage {D : Finset 𝔸} {c₁ : Tree S.R X}
    (hs : Supports (↑D : Set 𝔸) c₁) :
    FunSupports (↑D : Set 𝔸)
      fun y : Y => c₁.bind fun x => (Tree.ret (x, y) : Tree S.R (X × Y)) := by
  intro π hπ y
  rw [Tree.smul_bind, hs π hπ]
  congr 1
  funext x
  rw [Tree.smul_ret]
  show Tree.ret (π • π⁻¹ • x, π • y) = _
  rw [smul_inv_smul]

theorem PDiv.proof_seq_of (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) (hnb : M.Unblocked L) {D : Finset 𝔸} {c₁ : Tree S.R X}
    {c₂ : Tree S.R Y} {Z : Type u} [Nominal 𝔸 Z] {k : Y → Tree S.R Z}
    (hk : FunSupports (↑D : Set 𝔸) k) (hkd : ∀ y v, M.Diverges c₁ v → M.Diverges (k y) v)
    {w h₁ h₂ u r₁ : W} (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁)
    (hw : Join h₁ r₁ w) (hs₁ : Supports (↑D : Set 𝔸) c₁) (hs₂ : Supports (↑D : Set 𝔸) c₂)
    (hsw : supp w ⊆ D) (hdiv : M.PDiv D c₁ c₂ w) : M.Diverges (c₂.bind k) w := by
  have hD : D ∪ D ∪ supp w ⊆ D := by
    rw [Finset.union_self]
    exact Finset.union_subset subset_rfl hsw
  rcases PDiv.split hI hW hJ hL hc₁ hc₂ hu hw hs₁ hs₂ hD hdiv with
    h | ⟨B, e₂, v, h₂', r₁', s₂', hr, hc₂', hu', hv, hdv, hs₂', -, hvsub⟩
  · exact h.diverges.bind_left hE hk
  obtain ⟨g, -, hgv⟩ := join_swap hu' hv
  refine hr.proof_diverges_bind hk subset_rfl ?_
  rcases hL.proof_exits_or_diverges hI hnb hc₂' hgv hs₂' with ⟨B', y, v', hex⟩ | hdiv₂
  · obtain ⟨B₁, y₁, v₁, hexD, -⟩ := hex.exitsD hE (D ∪ B)
    have hD' : D ∪ supp v ⊆ D ∪ B := Finset.union_subset Finset.subset_union_left hvsub
    have h1 := hJ.proof_diverges_after hE hI hW hL hc₁ hc₂' hu' hv hs₁ hD' hexD hdv
    exact Diverges.bind_right hk hexD.exits
      (hexD.disjoint.mono_right Finset.subset_union_left) (hkd y₁ v₁ h1)
  · exact hdiv₂.bind_left hE hk

theorem PDiv.proof_seq (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) (hnb : M.Unblocked L) {D : Finset 𝔸} {c₁ : Tree S.R X}
    {c₂ : Tree S.R Y} {w h₁ h₂ u r₁ : W} (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁)
    (hw : Join h₁ r₁ w) (hs₁ : Supports (↑D : Set 𝔸) c₁) (hs₂ : Supports (↑D : Set 𝔸) c₂)
    (hsw : supp w ⊆ D) (hdiv : M.PDiv D c₁ c₂ w) :
    M.Diverges (c₂.bind fun y => c₁.bind fun x => Tree.ret (x, y)) w :=
  hdiv.proof_seq_of hE hI hW hJ hL hnb (proof_funSupports_seqImage hs₁)
    (fun y _ h => h.bind_left hE (proof_funSupports_pairRet y)) hc₁ hc₂ hu hw hs₁ hs₂ hsw

theorem DivD.proof_pDiv_of_seq_of (hI : M.NoInvent) {D : Finset 𝔸} {c₁ : Tree S.R X}
    {c₂ : Tree S.R Y} {Z : Type u} [Nominal 𝔸 Z] {k : Y → Tree S.R Z}
    (hkd : ∀ (y : Y) (D' : Finset 𝔸) (v : W), Supports (↑D' : Set 𝔸) c₁ → supp v ⊆ D' →
      M.DivD D' (k y) v → M.DivD D' c₁ v)
    {w : W} (hs₁ : Supports (↑D : Set 𝔸) c₁) (hs₂ : Supports (↑D : Set 𝔸) c₂)
    (hsw : supp w ⊆ D) (h : M.DivD D (c₂.bind k) w) : M.PDiv D c₁ c₂ w := by
  rcases h.of_bind hI hs₂ hsw with h₂ | ⟨B₂, y, w₂, e₂, hin⟩
  · exact h₂.pDiv_right c₁
  have hw₂ : supp w₂ ⊆ D ∪ B₂ := by
    intro a ha
    have := e₂.exits.supp_subset_union hI hs₂
      (by rw [supp_prod]; exact Finset.mem_union_right _ ha)
    simp only [Finset.mem_union] at this ⊢
    rcases this with (h | h) | h
    · exact Or.inl h
    · exact Or.inl (hsw h)
    · exact Or.inr h
  have hs₁' : Supports (↑(D ∪ B₂) : Set 𝔸) c₁ := fun π hπ =>
    hs₁ π fun a ha => hπ a (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 ha)))
  exact e₂.proof_reachesD.pDiv_right ((hkd y _ _ hs₁' hw₂ hin).pDiv_left (Tree.ret y))

theorem DivD.proof_pDiv_of_seq (hI : M.NoInvent) {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y}
    {w : W} (hs₁ : Supports (↑D : Set 𝔸) c₁) (hs₂ : Supports (↑D : Set 𝔸) c₂)
    (hsw : supp w ⊆ D)
    (h : M.DivD D (c₂.bind fun y => c₁.bind fun x => Tree.ret (x, y)) w) :
    M.PDiv D c₁ c₂ w := by
  refine h.proof_pDiv_of_seq_of hI (fun y D' v hs hv hin => ?_) hs₁ hs₂ hsw
  rcases hin.of_bind hI hs hv with h₁ | ⟨B₁, x, w₃, -, hret⟩
  · exact h₁
  · exact (proof_not_divD_ret hret).elim

theorem PStep.proof_swap {c₁ c₁' : Tree S.R X} {c₂ c₂' : Tree S.R Y} {w w' : W} {B : Finset 𝔸}
    (h : M.PStep c₁ c₂ w B c₁' c₂' w') : M.PStep c₂ c₁ w B c₂' c₁' w' := by
  cases h with
  | left hs => exact PStep.right hs
  | right hs => exact PStep.left hs

theorem PExits.proof_swap {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w w' : W}
    {B : Finset 𝔸} {x : X} {y : Y} (h : M.PExits D c₁ c₂ w B x y w') :
    M.PExits D c₂ c₁ w B y x w' := by
  induction h with
  | ret D x y w => exact PExits.ret D y x w
  | step hs hd _ ih => exact PExits.step hs.proof_swap hd ih

theorem PDiv.proof_swap {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w : W}
    (h : M.PDiv D c₁ c₂ w) : M.PDiv D c₂ c₁ w := by
  obtain ⟨I, hI, hstep⟩ := h
  refine ⟨fun D e₂ e₁ v => I D e₁ e₂ v, hI, ?_⟩
  intro D e₂ e₁ v hi
  rcases hstep D e₁ e₂ v hi with h0 | h0 | ⟨B, e₁', e₂', v', hs, hd, hi'⟩
  · exact Or.inr (Or.inl h0)
  · exact Or.inl h0
  · exact Or.inr (Or.inr ⟨B, e₂', e₁', v', hs.proof_swap, hd, hi'⟩)

namespace Sched

variable (𝒮 : M.Sched)

theorem proof_diverges_inter_seq (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) (hnb : M.Unblocked L) {D : Finset 𝔸} {c₁ : Tree S.R X}
    {c₂ : Tree S.R Y} {w h₁ h₂ u r₁ : W} (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁)
    (hw : Join h₁ r₁ w) (g : Known D c₁ c₂ w) :
    M.Diverges (𝒮.inter c₁ c₂) w ↔
      M.Diverges (c₂.bind fun y => c₁.bind fun x => Tree.ret (x, y)) w := by
  have hsi : Supports (↑D : Set 𝔸) (𝒮.inter c₁ c₂) := fun π hπ => by
    rw [𝒮.smul_inter, g.s₁ π hπ, g.s₂ π hπ]
  have hd := proof_funSupports_seqImage (Y := Y) g.s₁
  have hss : Supports (↑D : Set 𝔸)
      (c₂.bind fun y => c₁.bind fun x => (Tree.ret (x, y) : Tree S.R (X × Y))) := fun π hπ => by
    rw [Tree.smul_bind, g.s₂ π hπ]
    congr 1
    funext y
    rw [hd π hπ, smul_inv_smul]
  constructor
  · intro h
    exact ((𝒮.divD_inter_iff hI g).1 (h.divD hE hI hsi D)).proof_seq hE hI hW hJ hL hnb hc₁ hc₂ hu hw
      g.s₁ g.s₂ g.sw
  · intro h
    exact ((𝒮.divD_inter_iff hI g).2
      ((h.divD hE hI hss D).proof_pDiv_of_seq hI g.s₁ g.s₂ g.sw)).diverges

theorem proof_out_inter_seq (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) (hnb : M.Unblocked L) {D : Finset 𝔸} {c₁ : Tree S.R X}
    {c₂ : Tree S.R Y} {w h₁ h₂ u r₁ : W} (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁)
    (hw : Join h₁ r₁ w) (g : Known D c₁ c₂ w) :
    M.out (𝒮.inter c₁ c₂) w =
      M.out (c₂.bind fun y => c₁.bind fun x => Tree.ret (x, y)) w := by
  have hf₁ : ¬ M.Faults (𝒮.inter c₁ c₂) w :=
    𝒮.not_faults_inter hE hI g fun e₁ e₂ w' hr => hr.safe hJ hL.persInv hc₁ hc₂ hu hw
  have hf₂ : ¬ M.Faults
      (c₂.bind fun y => c₁.bind fun x => (Tree.ret (x, y) : Tree S.R (X × Y))) w := by
    intro hf
    obtain ⟨g', hg', hgw⟩ := join_swap hu hw
    rcases Halts.of_bind hE (fun π a w h => hE.fault π a w h) g.s₂
        ((faults_iff_halts M _ _).1 hf) ∅ with h | ⟨B₂, y, w₂, e₂, -, hin⟩
    · exact hL.persInv.not_faults hc₂ hgw ((faults_iff_halts M _ _).2 h)
    · obtain ⟨h₂', hj₂⟩ := hL.exits_frame e₂ hc₂ hgw
      obtain ⟨r, -, hjr⟩ := join_swap hg' hj₂
      rcases Halts.of_bind hE (fun π a w h => hE.fault π a w h) g.s₁ hin ∅ with
        h | ⟨B₁, x, w₃, -, -, hret⟩
      · exact hJ.not_faults hc₁ hjr ((faults_iff_halts M _ _).2 h)
      · obtain ⟨c', w', a, κ, hr, he, -⟩ := hret
        obtain ⟨rfl, -⟩ := M.reaches_eq_of_no_step (fun _ _ _ => M.not_step_ret) hr
        exact Tree.ret_ne_node _ a κ he
  rw [out_eq_iff]
  exact ⟨⟨fun h => (hf₁ h).elim, fun h => (hf₂ h).elim⟩, fun _ =>
    ⟨𝒮.exitsTo_inter_seq hE hI hW hJ hL hc₁ hc₂ hu hw g,
      𝒮.proof_diverges_inter_seq hE hI hW hJ hL hnb hc₁ hc₂ hu hw g⟩⟩

theorem proof_exitsD_inter_seq_left (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {L : Tree S.R X → W → Prop} {J : Tree S.R Y → W → Prop} (hL : M.LocalInv L)
    (hJ : M.PersInv J) {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w w' : W}
    {B : Finset 𝔸} {x : X} {y : Y} {h₁ h₂ u r₁ : W} (hc₁ : L c₁ h₁) (hc₂ : J c₂ h₂)
    (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (g : Known D c₁ c₂ w) :
    M.ExitsD D (𝒮.inter c₁ c₂) w B (x, y) w' ↔
      M.ExitsD D (c₁.bind fun x => c₂.bind fun y => Tree.ret (x, y)) w B (x, y) w' := by
  have hD : D ∪ D ∪ supp w ⊆ D := by
    rw [Finset.union_self]
    exact Finset.union_subset subset_rfl g.sw
  obtain ⟨g', hg', hgw⟩ := join_swap hu hw
  have hk := proof_funSupports_seqImage' (X := X) g.s₂
  rw [𝒮.exitsD_inter_iff hI g]
  constructor
  · intro h
    obtain ⟨B₁, B₂, w₁, e₁, e₂, rfl⟩ :=
      (pExits_iff_seq hI hW hJ hL hc₂ hc₁ hg' hgw g.s₂ g.s₁ hD).1 h.proof_swap
    refine e₁.bind hk ?_
    have hx : supp (𝔸 := 𝔸) x ⊆ D ∪ B₁ := by
      intro a ha
      have := e₁.exits.supp_subset_union hI g.s₁
        (by rw [supp_prod]; exact Finset.mem_union_left _ ha)
      simp only [Finset.mem_union] at this ⊢
      rcases this with (h | h) | h
      · exact Or.inl h
      · exact Or.inl (g.sw h)
      · exact Or.inr h
    have hr : FunSupports (↑(D ∪ B₁) : Set 𝔸)
        fun y : Y => (Tree.ret (x, y) : Tree S.R (X × Y)) := fun π hπ y =>
      proof_funSupports_retPair x π (fun a ha => hπ a (Finset.mem_coe.2 (hx (Finset.mem_coe.1 ha)))) y
    have := e₂.bind hr (ExitsD.ret _ (x, y) w')
    rwa [Finset.union_empty] at this
  · intro h
    obtain ⟨B₁, x', w₁, B₁', e₁, hin, rfl⟩ := h.of_bind hI c₁ rfl g.s₁ g.sw
    have hw₁ : supp w₁ ⊆ D ∪ B₁ := by
      intro a ha
      have := e₁.exits.supp_subset_union hI g.s₁
        (by rw [supp_prod]; exact Finset.mem_union_right _ ha)
      simp only [Finset.mem_union] at this ⊢
      rcases this with (h | h) | h
      · exact Or.inl h
      · exact Or.inl (g.sw h)
      · exact Or.inr h
    obtain ⟨B₂, y', w₃, B₃, e₂, hret, rfl⟩ := hin.of_bind hI c₂ rfl
      (Known.sup_mono g.s₂ Finset.subset_union_left) hw₁
    obtain ⟨rfl, hxy, rfl⟩ := (M.exits_ret_iff).1 hret.exits
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    rw [Finset.union_empty]
    exact (PExits.of_seq e₁ e₂).proof_swap

theorem proof_out_inter_seq_left (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {L : Tree S.R X → W → Prop} {J : Tree S.R Y → W → Prop} (hL : M.LocalInv L)
    (hJ : M.PersInv J) (hnb : M.Unblocked L) {D : Finset 𝔸} {c₁ : Tree S.R X}
    {c₂ : Tree S.R Y} {w h₁ h₂ u r₁ : W} (hc₁ : L c₁ h₁) (hc₂ : J c₂ h₂) (hu : Join h₂ u r₁)
    (hw : Join h₁ r₁ w) (g : Known D c₁ c₂ w) :
    M.out (𝒮.inter c₁ c₂) w =
      M.out (c₁.bind fun x => c₂.bind fun y => Tree.ret (x, y)) w := by
  obtain ⟨g', hg', hgw⟩ := join_swap hu hw
  have hk := proof_funSupports_seqImage' (X := X) g.s₂
  have hsi : Supports (↑D : Set 𝔸) (𝒮.inter c₁ c₂) := fun π hπ => by
    rw [𝒮.smul_inter, g.s₁ π hπ, g.s₂ π hπ]
  have hss : Supports (↑D : Set 𝔸)
      (c₁.bind fun x => c₂.bind fun y => (Tree.ret (x, y) : Tree S.R (X × Y))) := fun π hπ => by
    rw [Tree.smul_bind, g.s₁ π hπ]
    congr 1
    funext x
    rw [hk π hπ, smul_inv_smul]
  have hf₁ : ¬ M.Faults (𝒮.inter c₁ c₂) w :=
    𝒮.not_faults_inter hE hI g fun e₁ e₂ w' hr => hr.safe hL.persInv hJ hc₁ hc₂ hu hw
  have hf₂ : ¬ M.Faults
      (c₁.bind fun x => c₂.bind fun y => (Tree.ret (x, y) : Tree S.R (X × Y))) w := by
    intro hf
    rcases Halts.of_bind hE (fun π a w h => hE.fault π a w h) g.s₁
        ((faults_iff_halts M _ _).1 hf) ∅ with h | ⟨B₁, x, w₁, e₁, -, hin⟩
    · exact hL.persInv.not_faults hc₁ hw ((faults_iff_halts M _ _).2 h)
    · obtain ⟨h₁', hj₁⟩ := hL.exits_frame e₁ hc₁ hw
      obtain ⟨r, -, hjr⟩ := join_swap hu hj₁
      rcases Halts.of_bind hE (fun π a w h => hE.fault π a w h) g.s₂ hin ∅ with
        h | ⟨B₂, y, w₃, -, -, hret⟩
      · exact hJ.not_faults hc₂ hjr ((faults_iff_halts M _ _).2 h)
      · obtain ⟨c', w', a, κ, hr, he, -⟩ := hret
        obtain ⟨rfl, -⟩ := M.reaches_eq_of_no_step (fun _ _ _ => M.not_step_ret) hr
        exact Tree.ret_ne_node _ a κ he
  rw [out_eq_iff]
  refine ⟨⟨fun h => (hf₁ h).elim, fun h => (hf₂ h).elim⟩, fun _ => ⟨fun o => ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · rintro ⟨B, z, w', hex, rfl⟩
    obtain ⟨B₁, ⟨x, y⟩, w₁, hD, heq⟩ := hex.exitsD hE D
    exact ⟨B₁, (x, y), w₁,
      ((𝒮.proof_exitsD_inter_seq_left hI hW hL hJ hc₁ hc₂ hu hw g).1 hD).exits, heq⟩
  · rintro ⟨B, z, w', hex, rfl⟩
    obtain ⟨B₁, ⟨x, y⟩, w₁, hD, heq⟩ := hex.exitsD hE D
    exact ⟨B₁, (x, y), w₁,
      ((𝒮.proof_exitsD_inter_seq_left hI hW hL hJ hc₁ hc₂ hu hw g).2 hD).exits, heq⟩
  · intro h
    exact ((𝒮.divD_inter_iff hI g).1 (h.divD hE hI hsi D)).proof_swap.proof_seq_of hE hI hW hJ hL hnb hk
      (fun x _ h => h.bind_left hE (proof_funSupports_retPair x)) hc₂ hc₁ hg' hgw g.s₂ g.s₁ g.sw
  · intro h
    refine ((𝒮.divD_inter_iff hI g).2 (DivD.proof_pDiv_of_seq_of hI (fun x D' v hs hv hin => ?_)
      g.s₂ g.s₁ g.sw (h.divD hE hI hss D)).proof_swap).diverges
    rcases hin.of_bind hI hs hv with h₁ | ⟨B₁, y, w₃, -, hret⟩
    · exact h₁
    · exact (proof_not_divD_ret hret).elim

theorem proof_agree_inter_seq (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {𝒜₁ 𝒜₂ : S.Act → Prop} (h𝒜₁ : ∀ a, 𝒜₁ a → M.PersAct a) (h𝒜₂ : ∀ a, 𝒜₂ a → M.LocalAct a)
    (hnb : ∀ a, 𝒜₂ a → ∀ (w : W) O, M.step a w = some O → O.Nonempty)
    {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {s₁ s₂ : Finset 𝔸}
    (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (hA₁ : Acts 𝒜₁ c₁) (hA₂ : Acts 𝒜₂ c₂) {P₁ P₂ : Set W}
    (hf₁ : ∀ h ∈ P₁, ¬ M.Faults c₁ h) (hf₂ : ∀ h ∈ P₂, ¬ M.Faults c₂ h) :
    M.Agree (𝒮.inter c₁ c₂) (c₂.bind fun y => c₁.bind fun x => Tree.ret (x, y))
      (star P₁ P₂) := by
  rintro h ⟨h₁, h₂, hh₁, hh₂, hj⟩ g w hjw
  obtain ⟨r₁, hu, hw⟩ := join_assoc hj hjw
  have hnb' : M.Unblocked (fun (c : Tree S.R Y) (h : W) => Acts 𝒜₂ c ∧ ¬ M.Faults c h) := by
    intro c h g w a κ O hc _ e hst
    subst e
    exact hnb a hc.1.node.1 w O hst
  have mono : ∀ {Z : Type u} [MulAction (FinPerm 𝔸) Z] {t : Tree S.R Z} {s : Finset 𝔸},
      Supports (↑s : Set 𝔸) t → s ⊆ s₁ ∪ s₂ ∪ supp w →
      Supports (↑(s₁ ∪ s₂ ∪ supp w) : Set 𝔸) t := fun ht hsub π hπ =>
    ht π fun a ha => hπ a (Finset.mem_coe.2 (hsub (Finset.mem_coe.1 ha)))
  exact 𝒮.proof_out_inter_seq hE hI hW (persInv_acts hW h𝒜₁) (localInv_acts hW h𝒜₂) hnb'
    ⟨hA₁, hf₁ h₁ hh₁⟩ ⟨hA₂, hf₂ h₂ hh₂⟩ hu hw
    ⟨mono hs₁ (Finset.subset_union_left.trans Finset.subset_union_left),
      mono hs₂ (Finset.subset_union_right.trans Finset.subset_union_left),
      Finset.subset_union_right⟩

theorem proof_agree_inter_seq_left (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {𝒜₁ 𝒜₂ : S.Act → Prop} (h𝒜₁ : ∀ a, 𝒜₁ a → M.LocalAct a) (h𝒜₂ : ∀ a, 𝒜₂ a → M.PersAct a)
    (hnb : ∀ a, 𝒜₁ a → ∀ (w : W) O, M.step a w = some O → O.Nonempty)
    {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {s₁ s₂ : Finset 𝔸}
    (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (hA₁ : Acts 𝒜₁ c₁) (hA₂ : Acts 𝒜₂ c₂) {P₁ P₂ : Set W}
    (hf₁ : ∀ h ∈ P₁, ¬ M.Faults c₁ h) (hf₂ : ∀ h ∈ P₂, ¬ M.Faults c₂ h) :
    M.Agree (𝒮.inter c₁ c₂) (c₁.bind fun x => c₂.bind fun y => Tree.ret (x, y))
      (star P₁ P₂) := by
  rintro h ⟨h₁, h₂, hh₁, hh₂, hj⟩ g w hjw
  obtain ⟨r₁, hu, hw⟩ := join_assoc hj hjw
  have hnb' : M.Unblocked (fun (c : Tree S.R X) (h : W) => Acts 𝒜₁ c ∧ ¬ M.Faults c h) := by
    intro c h g w a κ O hc _ e hst
    subst e
    exact hnb a hc.1.node.1 w O hst
  have mono : ∀ {Z : Type u} [MulAction (FinPerm 𝔸) Z] {t : Tree S.R Z} {s : Finset 𝔸},
      Supports (↑s : Set 𝔸) t → s ⊆ s₁ ∪ s₂ ∪ supp w →
      Supports (↑(s₁ ∪ s₂ ∪ supp w) : Set 𝔸) t := fun ht hsub π hπ =>
    ht π fun a ha => hπ a (Finset.mem_coe.2 (hsub (Finset.mem_coe.1 ha)))
  exact 𝒮.proof_out_inter_seq_left hE hI hW (localInv_acts hW h𝒜₁) (persInv_acts hW h𝒜₂) hnb'
    ⟨hA₁, hf₁ h₁ hh₁⟩ ⟨hA₂, hf₂ h₂ hh₂⟩ hu hw
    ⟨mono hs₁ (Finset.subset_union_left.trans Finset.subset_union_left),
      mono hs₂ (Finset.subset_union_right.trans Finset.subset_union_left),
      Finset.subset_union_right⟩

theorem proof_inter_tripleTotal (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) (hnbJ : M.Unblocked J) (hnbL : M.Unblocked L) {c₁ : Tree S.R X}
    {c₂ : Tree S.R Y} {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
    (hT₁ : M.TripleTotal c₁ P₁ Q₁) (hT₂ : M.TripleTotal c₂ P₂ Q₂) {sQ₁ sQ₂ : Finset 𝔸}
    (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁) (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂) {s₁ s₂ : Finset 𝔸}
    (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (hJ₁ : ∀ h ∈ P₁, J c₁ h) (hL₂ : ∀ h ∈ P₂, L c₂ h) :
    M.TripleTotal (𝒮.inter c₁ c₂) (star P₁ P₂) (parPost 𝔸 Q₁ Q₂) := by
  refine ⟨𝒮.inter_triple hE hJ hL.persInv hT₁.1 hT₂.1 hQ₁ hQ₂ hs₁ hs₂ hJ₁ hL₂, ?_⟩
  rintro h ⟨h₁, h₂, hh₁, hh₂, hj⟩ g w hjw
  obtain ⟨r₁, hu, hw⟩ := join_assoc hj hjw
  obtain ⟨g', -, hgw⟩ := join_swap hu hw
  have mono : ∀ {Z : Type u} [MulAction (FinPerm 𝔸) Z] {t : Tree S.R Z} {s : Finset 𝔸},
      Supports (↑s : Set 𝔸) t → s ⊆ s₁ ∪ s₂ ∪ supp w →
      Supports (↑(s₁ ∪ s₂ ∪ supp w) : Set 𝔸) t := fun ht hsub π hπ =>
    ht π fun a ha => hπ a (Finset.mem_coe.2 (hsub (Finset.mem_coe.1 ha)))
  have gk : Known (s₁ ∪ s₂ ∪ supp w) c₁ c₂ w :=
    ⟨mono hs₁ (Finset.subset_union_left.trans Finset.subset_union_left),
      mono hs₂ (Finset.subset_union_right.trans Finset.subset_union_left),
      Finset.subset_union_right⟩
  constructor
  · intro hdiv
    have hsi : Supports (↑(s₁ ∪ s₂ ∪ supp w) : Set 𝔸) (𝒮.inter c₁ c₂) := fun π hπ => by
      rw [𝒮.smul_inter, gk.s₁ π hπ, gk.s₂ π hπ]
    have hp := (𝒮.divD_inter_iff hI gk).1 (hdiv.divD hE hI hsi _)
    have hD : (s₁ ∪ s₂ ∪ supp w) ∪ (s₁ ∪ s₂ ∪ supp w) ∪ supp w ⊆ s₁ ∪ s₂ ∪ supp w := by
      rw [Finset.union_self]
      exact Finset.union_subset subset_rfl gk.sw
    rcases PDiv.split hI hW hJ hL (hJ₁ _ hh₁) (hL₂ _ hh₂) hu hw gk.s₁ gk.s₂ hD hp with
      h | ⟨B, e₂, v, h₂', r₁', s₂', -, -, -, hjv, hdv, -, -, -⟩
    · exact (hT₂.2 h₂ hh₂ g' w hgw).1 h.diverges
    · exact (hT₁.2 h₁ hh₁ r₁' v hjv).1 hdv
  · refine 𝒮.not_blocked_inter hE hI gk fun e₁ e₂ w' hr => ?_
    obtain ⟨h₁', h₂', r₁', he₁, he₂, hu', hw'⟩ :=
      hr.inv hJ hL.persInv (hJ₁ _ hh₁) (hL₂ _ hh₂) hu hw
    obtain ⟨r₂, -, hw₂⟩ := join_swap hu' hw'
    exact ⟨fun a κ e hst => Set.not_nonempty_empty (hnbJ he₁ hw' e hst),
      fun a κ e hst => Set.not_nonempty_empty (hnbL he₂ hw₂ e hst)⟩

theorem proof_inter_tripleTotal_acts (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {𝒜₁ 𝒜₂ : S.Act → Prop} (h𝒜₁ : ∀ a, 𝒜₁ a → M.PersAct a) (h𝒜₂ : ∀ a, 𝒜₂ a → M.LocalAct a)
    (hnb₁ : ∀ a, 𝒜₁ a → ∀ (w : W) O, M.step a w = some O → O.Nonempty)
    (hnb₂ : ∀ a, 𝒜₂ a → ∀ (w : W) O, M.step a w = some O → O.Nonempty)
    {c₁ : Tree S.R X} {c₂ : Tree S.R Y} (hA₁ : Acts 𝒜₁ c₁) (hA₂ : Acts 𝒜₂ c₂)
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
    (hT₁ : M.TripleTotal c₁ P₁ Q₁) (hT₂ : M.TripleTotal c₂ P₂ Q₂) {sQ₁ sQ₂ : Finset 𝔸}
    (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁) (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂) {s₁ s₂ : Finset 𝔸}
    (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) :
    M.TripleTotal (𝒮.inter c₁ c₂) (star P₁ P₂) (parPost 𝔸 Q₁ Q₂) := by
  refine 𝒮.proof_inter_tripleTotal hE hI hW (persInv_acts hW h𝒜₁) (localInv_acts hW h𝒜₂) ?_ ?_
    hT₁ hT₂ hQ₁ hQ₂ hs₁ hs₂ (fun h hh => ⟨hA₁, (hT₁.1 h hh _ _ (join_emp h)).1⟩)
    (fun h hh => ⟨hA₂, (hT₂.1 h hh _ _ (join_emp h)).1⟩)
  · intro c h g w a κ O hc _ e hst
    subst e
    exact hnb₁ a hc.1.node.1 w O hst
  · intro c h g w a κ O hc _ e hst
    subst e
    exact hnb₂ a hc.1.node.1 w O hst

end Sched

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem GLocal.proof_nonempty
    (hnb₀ : ∀ (a : S₀.Act) (w : W) O, M₀.step a w = some O → O.Nonempty)
    {a : (ghostSig 𝔸 S₀ El W).Act} (h : GLocal El M₀ a) (w : W)
    (O : Set (Res 𝔸 ((ghostSig 𝔸 S₀ El W).Ret a.kind × W)))
    (hst : (M₀.withGhost El).step a w = some O) : O.Nonempty := by
  cases h with
  | base a ha => exact hnb₀ a w O hst
  | @exhale s 𝓟 hd =>
    have h1 : orFault (exhaleSet (A := El s) 𝓟 w) = some O := hst
    rw [← orFault_eq_some h1]
    exact orFault_ne_none fun h0 => Option.some_ne_none O (h1.symm.trans h0)
  | @observe s 𝓟 hf =>
    have h1 : orFault (observeSet (A := El s) 𝓟 w) = some O := hst
    rw [← orFault_eq_some h1]
    exact orFault_ne_none fun h0 => Option.some_ne_none O (h1.symm.trans h0)
  | new =>
    have h1 : some (newSet (𝔸 := 𝔸) w) = some O := hst
    rw [← Option.some.inj h1]
    obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) w)
    exact ⟨_, l, hl, rfl⟩

theorem Sched.proof_agree_inter_seq_ghost (𝒮 : (M₀.withGhost El).Sched) (hE₀ : M₀.Equivariant)
    (hI₀ : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb₀ : ∀ (a : S₀.Act) (w : W) O, M₀.step a w = some O → O.Nonempty)
    {c₁ : Tree (ghostSig 𝔸 S₀ El W).R X} {c₂ : Tree (ghostSig 𝔸 S₀ El W).R Y}
    (hA₁ : Acts (fun a => GAct El M₀ a ∨ a = 𝒮.ch) c₁)
    (hA₂ : Acts (fun a => GLocal El M₀ a ∨ a = 𝒮.ch) c₂)
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
    (hT₁ : (M₀.withGhost El).Triple c₁ P₁ Q₁) (hT₂ : (M₀.withGhost El).Triple c₂ P₂ Q₂)
    {s₁ s₂ : Finset 𝔸} (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) :
    (M₀.withGhost El).Agree (𝒮.inter c₁ c₂)
      (c₂.bind fun y => c₁.bind fun x => Tree.ret (x, y)) (star P₁ P₂) :=
  𝒮.proof_agree_inter_seq (withGhost_equivariant hE₀) (withGhost_noInvent hI₀ hW1) hW1
    (fun a ha => 𝒮.ghost_persAct hW1 a ha)
    (fun a ha => by
      rcases ha with h | rfl
      · exact h.localAct hW1
      · exact 𝒮.localAct)
    (fun a ha w O hst => by
      rcases ha with h | rfl
      · exact h.proof_nonempty hnb₀ w O hst
      · rw [𝒮.step_eq] at hst
        rw [← Option.some.inj hst]
        exact ⟨_, Or.inl rfl⟩)
    hs₁ hs₂ hA₁ hA₂ (fun h hh => (hT₁ h hh _ _ (join_emp h)).1)
    (fun h hh => (hT₂ h hh _ _ (join_emp h)).1)

theorem Sched.proof_agree_inter_seq_left_ghost (𝒮 : (M₀.withGhost El).Sched) (hE₀ : M₀.Equivariant)
    (hI₀ : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb₀ : ∀ (a : S₀.Act) (w : W) O, M₀.step a w = some O → O.Nonempty)
    {c₁ : Tree (ghostSig 𝔸 S₀ El W).R X} {c₂ : Tree (ghostSig 𝔸 S₀ El W).R Y}
    (hA₁ : Acts (fun a => GLocal El M₀ a ∨ a = 𝒮.ch) c₁)
    (hA₂ : Acts (fun a => GAct El M₀ a ∨ a = 𝒮.ch) c₂)
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
    (hT₁ : (M₀.withGhost El).Triple c₁ P₁ Q₁) (hT₂ : (M₀.withGhost El).Triple c₂ P₂ Q₂)
    {s₁ s₂ : Finset 𝔸} (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) :
    (M₀.withGhost El).Agree (𝒮.inter c₁ c₂)
      (c₁.bind fun x => c₂.bind fun y => Tree.ret (x, y)) (star P₁ P₂) :=
  𝒮.proof_agree_inter_seq_left (withGhost_equivariant hE₀) (withGhost_noInvent hI₀ hW1) hW1
    (fun a ha => by
      rcases ha with h | rfl
      · exact h.localAct hW1
      · exact 𝒮.localAct)
    (fun a ha => 𝒮.ghost_persAct hW1 a ha)
    (fun a ha w O hst => by
      rcases ha with h | rfl
      · exact h.proof_nonempty hnb₀ w O hst
      · rw [𝒮.step_eq] at hst
        rw [← Option.some.inj hst]
        exact ⟨_, Or.inl rfl⟩)
    hs₁ hs₂ hA₁ hA₂ (fun h hh => (hT₁ h hh _ _ (join_emp h)).1)
    (fun h hh => (hT₂ h hh _ _ (join_emp h)).1)

theorem Sched.proof_inter_tripleTotal_ghost (𝒮 : (M₀.withGhost El).Sched) (hE₀ : M₀.Equivariant)
    (hI₀ : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb₀ : ∀ (a : S₀.Act) (w : W) O, M₀.step a w = some O → O.Nonempty)
    {c₁ : Tree (ghostSig 𝔸 S₀ El W).R X} {c₂ : Tree (ghostSig 𝔸 S₀ El W).R Y}
    (hA₁ : Acts (fun a => GLocal El M₀ a ∨ a = 𝒮.ch) c₁)
    (hA₂ : Acts (fun a => GLocal El M₀ a ∨ a = 𝒮.ch) c₂)
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
    (hT₁ : (M₀.withGhost El).TripleTotal c₁ P₁ Q₁)
    (hT₂ : (M₀.withGhost El).TripleTotal c₂ P₂ Q₂) {sQ₁ sQ₂ : Finset 𝔸}
    (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁) (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂) {s₁ s₂ : Finset 𝔸}
    (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) :
    (M₀.withGhost El).TripleTotal (𝒮.inter c₁ c₂) (star P₁ P₂) (parPost 𝔸 Q₁ Q₂) := by
  have hloc : ∀ a, (GLocal El M₀ a ∨ a = 𝒮.ch) → (M₀.withGhost El).LocalAct a := fun a ha => by
    rcases ha with h | rfl
    · exact h.localAct hW1
    · exact 𝒮.localAct
  have hnb : ∀ a, (GLocal El M₀ a ∨ a = 𝒮.ch) → ∀ (w : W) O,
      (M₀.withGhost El).step a w = some O → O.Nonempty := fun a ha w O hst => by
    rcases ha with h | rfl
    · exact h.proof_nonempty hnb₀ w O hst
    · rw [𝒮.step_eq] at hst
      rw [← Option.some.inj hst]
      exact ⟨_, Or.inl rfl⟩
  exact 𝒮.proof_inter_tripleTotal_acts (withGhost_equivariant hE₀) (withGhost_noInvent hI₀ hW1) hW1
    (fun a ha => (hloc a ha).persAct) hloc hnb hnb hA₁ hA₂ hT₁ hT₂ hQ₁ hQ₂ hs₁ hs₂

end Ghost

end Machine

end SSA
