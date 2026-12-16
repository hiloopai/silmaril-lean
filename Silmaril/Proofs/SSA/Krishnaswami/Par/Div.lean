module

public import Silmaril.SSA.Krishnaswami.Par.Div.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Div.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

theorem PersInv.proof_reaches {J : Tree S.R X → W → Prop} (hJ : M.PersInv J) {c c' : Tree S.R X}
    {w w' : W} (h : M.Reaches c w c' w') :
    ∀ {h₀ g : W}, J c h₀ → Join h₀ g w → ∃ h', Join h' g w' ∧ J c' h' := by
  induction h with
  | refl c w => exact fun hc hj => ⟨_, hj, hc⟩
  | step hs _ ih =>
    intro h₀ g hc hj
    obtain ⟨hm, hjm, hcm⟩ := hJ.frame hc hj hs
    exact ih hcm hjm

theorem LocalInv.proof_exits_frame {L : Tree S.R X → W → Prop} (hL : M.LocalInv L) {c : Tree S.R X}
    {w w' : W} {B : Finset 𝔸} {x : X} (h : M.Exits c w B x w') :
    ∀ {h₀ g : W}, L c h₀ → Join h₀ g w → ∃ h', Join h' g w' := by
  induction h with
  | ret x w => exact fun _ hj => ⟨_, hj⟩
  | step hs _ ih =>
    intro h₀ g hc hj
    obtain ⟨hm, hjm, hcm⟩ := hL.frame hc hj hs
    exact ih hcm hjm

namespace Hist

variable {J : Tree S.R X → W → Prop} {g : W} {E : Finset 𝔸}

theorem proof_mono {E' : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {N : Finset 𝔸}
    (H : M.Hist J g E c h N c' h') (hE : E ⊆ E') : M.Hist J g E' c h N c' h' := by
  induction H with
  | refl => exact Hist.refl
  | snoc _ hc hj hs hj' hsub ih => exact Hist.snoc ih hc hj hs hj' (hsub.trans hE)

theorem proof_supp_part {c c' : Tree S.R X} {h h' : W} {N : Finset 𝔸}
    (H : M.Hist J g E c h N c' h') (h0 : supp (𝔸 := 𝔸) h ⊆ E) : supp (𝔸 := 𝔸) h' ⊆ E := by
  cases H with
  | refl => exact h0
  | snoc _ _ _ _ _ hsub => exact hsub

theorem proof_reaches {c c' : Tree S.R X} {h h' : W} {N : Finset 𝔸} (H : M.Hist J g E c h N c' h')
    {w : W} (hj : Join h g w) : ∃ w', Join h' g w' ∧ M.Reaches c w c' w' := by
  induction H with
  | refl => exact ⟨w, hj, Reaches.refl _ _⟩
  | snoc _ _ hj' hs hj'' _ ih =>
    obtain ⟨w₁, hj₁, hr⟩ := ih
    rw [join_func hj₁ hj'] at hr
    exact ⟨_, hj'', hr.tail hs⟩

theorem proof_move (hJ : M.PersInv J) {c c' : Tree S.R X} {h h' : W} {N : Finset 𝔸}
    (H : M.Hist J g E c h N c' h') {g₂ : W}
    (fits : ∀ x : W, supp (𝔸 := 𝔸) x ⊆ E → (∃ y, Join x g y) → ∃ y, Join x g₂ y)
    (h0 : supp (𝔸 := 𝔸) h ⊆ E) (hN : Disjoint N (supp g₂)) : M.Hist J g₂ E c h N c' h' := by
  induction H with
  | refl => exact Hist.refl
  | snoc H hc hj hs hj' hsub ih =>
    rw [Finset.disjoint_union_left] at hN
    obtain ⟨y, hy⟩ := fits _ (H.proof_supp_part h0) ⟨_, hj⟩
    obtain ⟨y', hy'⟩ := fits _ hsub ⟨_, hj'⟩
    exact Hist.snoc (ih hN.1) hc hy (hJ.move hc hj hs hj' hy hy' hN.2) hy' hsub

end Hist

variable (M)

variable {M}

namespace CongrInv

variable {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} {c₁ : Tree S.R X} {h₁ u : W}
  {Dt : Finset 𝔸} {e₂ : Tree S.R Y} {v h₂ r₁ : W} {s₂ Do : Finset 𝔸} {ci : Tree S.R X}
  {hi w : W} {N si : Finset 𝔸}

theorem proof_left (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hJ : M.PersInv J)
    (k : M.CongrInv J L c₁ h₁ u Dt e₂ v h₂ r₁ s₂ Do ci hi w N si) {B : Finset 𝔸}
    {ci' : Tree S.R X} {w' : W} (hs : M.Step ci w B ci' w') (hd : Disjoint B Do)
    (hp' : M.PDiv (Do ∪ B) ci' e₂ w') :
    ∃ hi', M.CongrInv J L c₁ h₁ u Dt e₂ v h₂ r₁ s₂ (Do ∪ B) ci' hi' w' (N ∪ B)
      (si ∪ supp w ∪ B) := by
  obtain ⟨hi', hj', hc'⟩ := hJ.frame k.jc k.jw hs
  obtain ⟨hsi', hsw'⟩ := hs.supports hI k.sis
  have hbig : si ∪ supp w ∪ B ⊆ Do ∪ B := by
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with (h | h) | h
    · exact Or.inl (k.sisub h)
    · exact Or.inl (k.wsub h)
    · exact Or.inr h
  have hhi' : supp (𝔸 := 𝔸) hi' ⊆ Do ∪ B := by
    intro a ha
    refine hbig (hsw' ?_)
    rw [hW _ _ _ hj']
    exact Finset.mem_union_left _ ha
  refine ⟨hi', k.sub.trans Finset.subset_union_left, hp', hc', k.lc, k.ju, hj', k.jv,
    Hist.snoc (k.hist.proof_mono Finset.subset_union_left) k.jc k.jw hs hj' hhi',
    Finset.union_subset_union_left k.nsub, ?_, hsi', hbig, hsw'.trans hbig, k.s₂s, k.s₂sub,
    k.vsub⟩
  rw [Finset.disjoint_union_left]
  exact ⟨k.ndis, hd.mono_right k.sub⟩

theorem proof_right (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hJ : M.PersInv J) (hL : M.LocalInv L)
    (k : M.CongrInv J L c₁ h₁ u Dt e₂ v h₂ r₁ s₂ Do ci hi w N si) {B : Finset 𝔸}
    {e₂' : Tree S.R Y} {w' : W} (hs : M.Step e₂ w B e₂' w') (hd : Disjoint B Do)
    (hp' : M.PDiv (Do ∪ B) ci e₂' w') :
    ∃ v' h₂' r₁', M.Step e₂ v B e₂' v' ∧ Disjoint B Dt ∧
      M.CongrInv J L c₁ h₁ u (Dt ∪ B) e₂' v' h₂' r₁' (s₂ ∪ supp v ∪ B) (Do ∪ B) ci hi w' N
        si := by
  obtain ⟨r₂, hr₂, hw₂⟩ := join_swap k.ju k.jw
  obtain ⟨r₂s, hr₂s, hv₂⟩ := join_swap k.ju k.jv
  obtain ⟨h₂', hw', hc₂'⟩ := hL.frame k.lc hw₂ hs
  have hr₂sv : supp (𝔸 := 𝔸) r₂s ⊆ supp v := by
    rw [hW _ _ _ hv₂]; exact Finset.subset_union_right
  have hBDt : Disjoint B Dt := hd.mono_right k.sub
  obtain ⟨v', hv', hsv⟩ := hL.move k.lc hw₂ hs hw' hv₂ (hBDt.mono_right (hr₂sv.trans k.vsub))
  obtain ⟨r₁', hr₁', hv₁'⟩ := join_swap hr₂s hv'
  obtain ⟨r₁'', hr₁'', hw₁'⟩ := join_swap hr₂ hw'
  have er : r₁'' = r₁' := join_func hr₁'' hr₁'
  subst er
  obtain ⟨hs₂', hsv'⟩ := hsv.supports hI k.s₂s
  obtain ⟨-, hsw'⟩ := hs.supports hI k.s₂s
  have hbig : s₂ ∪ supp v ∪ B ⊆ Dt ∪ B := by
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with (h | h) | h
    · exact Or.inl (k.s₂sub h)
    · exact Or.inl (k.vsub h)
    · exact Or.inr h
  have hh₁ : supp (𝔸 := 𝔸) h₁ ⊆ Do := by
    intro a ha
    refine k.sub (k.vsub ?_)
    rw [hW _ _ _ k.jv]
    exact Finset.mem_union_left _ ha
  have hu_sub : supp (𝔸 := 𝔸) u ⊆ Do := by
    intro a ha
    refine k.sub (k.vsub (hr₂sv ?_))
    rw [hW _ _ _ hr₂s]
    exact Finset.mem_union_right _ ha
  -- the history of the first thread, in the new frame
  have hist' : M.Hist J r₁'' Do c₁ h₁ N ci hi := by
    refine k.hist.proof_move hJ ?_ hh₁ ?_
    · rintro x hx ⟨y, hy⟩
      obtain ⟨rx, hrx, hy₂⟩ := join_swap k.ju hy
      have hdx : Disjoint B (supp rx) := by
        rw [hW _ _ _ hrx, Finset.disjoint_union_right]
        exact ⟨hd.mono_right hx, hd.mono_right hu_sub⟩
      obtain ⟨y', hy', -⟩ := hL.move k.lc hw₂ hs hw' hy₂ hdx
      obtain ⟨r, hr, hxr⟩ := join_swap hrx hy'
      rw [join_func hr hr₁''] at hxr
      exact ⟨y', hxr⟩
    · rw [Finset.disjoint_left]
      intro a haN har
      have h1 : a ∈ supp (𝔸 := 𝔸) v' := by
        rw [hW _ _ _ hv₁']; exact Finset.mem_union_right _ har
      have h2 := hbig (hsv' h1)
      rcases Finset.mem_union.1 h2 with h2 | h2
      · exact Finset.disjoint_left.1 k.ndis haN h2
      · exact Finset.disjoint_left.1 hd h2 (k.nsub haN)
  refine ⟨v', h₂', r₁'', hsv, hBDt, Finset.union_subset_union_left k.sub, hp', k.jc, hc₂',
    hr₁'', hw₁', hv₁', hist'.proof_mono Finset.subset_union_left,
    k.nsub.trans Finset.subset_union_left, ?_, k.sis, k.sisub.trans Finset.subset_union_left,
    ?_, hs₂', hbig, hsv'.trans hbig⟩
  · rw [Finset.disjoint_union_right]
    exact ⟨k.ndis, (hd.mono_right k.nsub).symm⟩
  · intro a ha
    have := hsw' ha
    simp only [Finset.mem_union] at this ⊢
    rcases this with (h | h) | h
    · exact Or.inl (k.sub (k.s₂sub h))
    · exact Or.inl (k.wsub h)
    · exact Or.inr h

theorem proof_stops (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hJ : M.PersInv J)
    (k : M.CongrInv J L c₁ h₁ u Dt e₂ v h₂ r₁ s₂ Do ci hi w N si)
    (hb : ¬ ∃ (Do : Finset 𝔸) (ci : Tree S.R X) (hi w : W) (N si B : Finset 𝔸)
      (e₂' : Tree S.R Y) (w' : W), M.CongrInv J L c₁ h₁ u Dt e₂ v h₂ r₁ s₂ Do ci hi w N si ∧
        M.Step e₂ w B e₂' w' ∧ Disjoint B Do ∧ M.PDiv (Do ∪ B) ci e₂' w')
    (hbot : e₂ ≠ ⊥) : M.Diverges c₁ v := by
  have hdv : M.Diverges ci w := by
    refine ⟨fun c w => ∃ Do hi N si, M.CongrInv J L c₁ h₁ u Dt e₂ v h₂ r₁ s₂ Do c hi w N si,
      ⟨Do, hi, N, si, k⟩, ?_⟩
    rintro c w ⟨Do, hi, N, si, k⟩
    rcases k.div.unfold with h0 | h0 | ⟨B, c', e₂', w', hs, hd, hp'⟩
    · exact Or.inl h0
    · exact (hbot h0).elim
    · cases hs with
      | left hs =>
        obtain ⟨hi', k'⟩ := k.proof_left hI hW hJ hs hd hp'
        exact Or.inr ⟨B, c', w', hs, _, hi', _, _, k'⟩
      | right hs => exact (hb ⟨Do, c, hi, w, N, si, B, e₂', w', k, hs, hd, hp'⟩).elim
  obtain ⟨w₁, hj₁, hreach⟩ := k.hist.proof_reaches k.jv
  rw [join_func hj₁ k.jw] at hreach
  exact hreach.diverges hdv

end CongrInv

theorem PDiv.proof_split (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) {c₁ : Tree S.R X} {h₁ u : W} {D : Finset 𝔸} {c₂ : Tree S.R Y}
    {w h₂ r₁ : W} {s₁ s₂ : Finset 𝔸} (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁)
    (hw : Join h₁ r₁ w) (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (hD : s₁ ∪ s₂ ∪ supp w ⊆ D) (hdiv : M.PDiv D c₁ c₂ w) :
    M.DivD D c₂ w ∨ ∃ (B : Finset 𝔸) (e₂ : Tree S.R Y) (v h₂' r₁' : W) (s₂' : Finset 𝔸),
      M.ReachesD D c₂ w B e₂ v ∧ L e₂ h₂' ∧ Join h₂' u r₁' ∧ Join h₁ r₁' v ∧ M.Diverges c₁ v ∧
        Supports (↑s₂' : Set 𝔸) e₂ ∧ s₂' ⊆ D ∪ B ∧ supp v ⊆ D ∪ B := by
  have hDs₁ : s₁ ⊆ D := fun a ha => hD (by simp [ha])
  have hDs₂ : s₂ ⊆ D := fun a ha => hD (by simp [ha])
  have hDw : supp w ⊆ D := fun a ha => hD (by simp [ha])
  -- the second thread stops somewhere
  let T : Finset 𝔸 → Tree S.R Y → W → Prop := fun Dt e₂ v =>
    ∃ (B : Finset 𝔸) (e₂' : Tree S.R Y) (v' h₂' r₁' : W) (s₂' : Finset 𝔸),
      M.ReachesD Dt e₂ v B e₂' v' ∧ L e₂' h₂' ∧ Join h₂' u r₁' ∧ Join h₁ r₁' v' ∧
        M.Diverges c₁ v' ∧ Supports (↑s₂' : Set 𝔸) e₂' ∧ s₂' ⊆ Dt ∪ B ∧ supp v' ⊆ Dt ∪ B
  by_cases hT : T D c₂ w
  · exact Or.inr hT
  refine Or.inl ⟨fun Dt e₂ v => (∃ h₂ r₁ s₂ Do ci hi w N si,
      M.CongrInv J L c₁ h₁ u Dt e₂ v h₂ r₁ s₂ Do ci hi w N si) ∧ ¬ T Dt e₂ v,
    ⟨⟨h₂, r₁, s₂, D, c₁, h₁, w, ∅, s₁, ?_⟩, hT⟩, ?_⟩
  · exact ⟨subset_rfl, hdiv, hc₁, hc₂, hu, hw, hw, Hist.refl, Finset.empty_subset _,
      Finset.disjoint_empty_left _, hs₁, hDs₁, hDw, hs₂, hDs₂, hDw⟩
  rintro Dt e₂ v ⟨⟨h₂, r₁, s₂, Do, ci, hi, w, N, si, k⟩, hnT⟩
  by_cases hb : ∃ (Do : Finset 𝔸) (ci : Tree S.R X) (hi w : W) (N si B : Finset 𝔸)
      (e₂' : Tree S.R Y) (w' : W), M.CongrInv J L c₁ h₁ u Dt e₂ v h₂ r₁ s₂ Do ci hi w N si ∧
        M.Step e₂ w B e₂' w' ∧ Disjoint B Do ∧ M.PDiv (Do ∪ B) ci e₂' w'
  · -- after some steps of the first thread, the second thread steps
    obtain ⟨Do, ci, hi, w, N, si, B, e₂', w', k, hs, hd, hp'⟩ := hb
    obtain ⟨v', h₂', r₁', hsv, hBDt, k'⟩ := k.proof_right hI hW hJ hL hs hd hp'
    refine Or.inr ⟨B, e₂', v', hsv, hBDt, ⟨_, _, _, _, _, _, _, _, _, k'⟩, ?_⟩
    rintro ⟨B', e₂'', v'', h₂'', r₁'', s₂'', hr, h1, h2, h3, h4, h5, h6, h7⟩
    refine hnT ⟨B ∪ B', e₂'', v'', h₂'', r₁'', s₂'', ReachesD.step hsv hBDt hr, h1, h2, h3, h4,
      h5, ?_, ?_⟩
    · rwa [← Finset.union_assoc]
    · rwa [← Finset.union_assoc]
  · by_cases hbot : e₂ = ⊥
    · exact Or.inl hbot
    -- only the first thread steps
    exact (hnT ⟨∅, e₂, v, h₂, r₁, s₂, ReachesD.refl _ _ _, k.lc, k.ju, k.jv,
      k.proof_stops hI hW hJ hb hbot, k.s₂s, by rw [Finset.union_empty]; exact k.s₂sub,
      by rw [Finset.union_empty]; exact k.vsub⟩).elim

theorem PDiv.proof_congr (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) {c₁ c₁' : Tree S.R X} {h₁ u : W} {s₁' : Finset 𝔸}
    (hs₁' : Supports (↑s₁' : Set 𝔸) c₁')
    (hagree : ∀ g w, Join h₁ g w → M.Diverges c₁ w → M.Diverges c₁' w)
    {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ r₁ : W} {s₁ s₂ : Finset 𝔸} (hc₁ : J c₁ h₁)
    (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (hs₁ : Supports (↑s₁ : Set 𝔸) c₁)
    (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) (hD : s₁ ∪ s₂ ∪ supp w ⊆ D) (hdiv : M.PDiv D c₁ c₂ w) :
    M.PDiv D c₁' c₂ w := by
  rcases PDiv.proof_split hI hW hJ hL hc₁ hc₂ hu hw hs₁ hs₂ hD hdiv with
    h | ⟨B, e₂, v, h₂', r₁', s₂', hr, -, -, hjv, hdv, -, -, -⟩
  · exact h.pDiv_right c₁'
  · exact hr.pDiv_right (((hagree _ _ hjv hdv).divD hE hI hs₁' _).pDiv_left e₂)

end Machine

end SSA
