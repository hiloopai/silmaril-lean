module

public import Silmaril.SSA.Krishnaswami599.RA.Atomic.World.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.SchedNom.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolParts.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/WorldStep.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Views

theorem proof_supp_setView_subset (𝒱 : Views 𝔸) (i : Thr 𝔸) (V : RA.View 𝔸) :
    supp (𝔸 := 𝔸) (𝒱.setView i V) ⊆ supp 𝒱 ∪ supp V ∪ supp i := by
  rw [supp_eq 𝒱]
  cases i with
  | inl a =>
    show supp (𝔸 := 𝔸) (mk 𝒱.main (𝒱.thr.insert a V) 𝒱.lk) ⊆ _
    rw [supp_mk]
    intro x hx
    simp only [Finset.mem_union] at hx ⊢
    rcases hx with hx | hx | hx
    · exact Or.inl (Or.inl (Or.inl hx))
    · have := FMap.supp_insert_subset _ _ _ hx
      rw [Finset.mem_insert, Finset.mem_union] at this
      rcases this with rfl | h | h
      · right
        rw [show supp (𝔸 := 𝔸) (Sum.inl x : Thr 𝔸) = {x} from by
          rw [supp_inl, supp_name]]
        exact Finset.mem_singleton_self x
      · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (Or.inr (Or.inr hx)))
  | inr u =>
    show supp (𝔸 := 𝔸) (mk V 𝒱.thr 𝒱.lk) ⊆ _
    rw [supp_mk]
    intro x hx
    simp only [Finset.mem_union] at hx ⊢
    rcases hx with hx | hx | hx
    · exact Or.inl (Or.inr hx)
    · exact Or.inl (Or.inl (Or.inr (Or.inl hx)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr hx)))

theorem proof_supp_setLock_subset (𝒱 : Views 𝔸) (ℓ : 𝔸) (V : RA.View 𝔸) :
    supp (𝔸 := 𝔸) (𝒱.setLock ℓ V) ⊆ insert ℓ (supp 𝒱 ∪ supp V) := by
  rw [supp_eq 𝒱]
  show supp (𝔸 := 𝔸) (mk 𝒱.main 𝒱.thr (𝒱.lk.insert ℓ V)) ⊆ _
  rw [supp_mk]
  intro x hx
  simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
  rcases hx with hx | hx | hx
  · exact Or.inr (Or.inl (Or.inl hx))
  · exact Or.inr (Or.inl (Or.inr (Or.inl hx)))
  · have := FMap.supp_insert_subset _ _ _ hx
    rw [Finset.mem_insert, Finset.mem_union] at this
    rcases this with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr h)

theorem proof_supp_dropLock_subset (𝒱 : Views 𝔸) (ℓ : 𝔸) :
    supp (𝔸 := 𝔸) (𝒱.dropLock ℓ) ⊆ supp 𝒱 := by
  rw [supp_eq 𝒱]
  show supp (𝔸 := 𝔸) (mk 𝒱.main 𝒱.thr (𝒱.lk.erase ℓ)) ⊆ _
  rw [supp_mk]
  exact Finset.union_subset_union_right
    (Finset.union_subset_union_right (FMap.supp_erase_subset _ _))

theorem proof_supp_dropThr_subset (𝒱 : Views 𝔸) (a : 𝔸) :
    supp (𝔸 := 𝔸) (𝒱.dropThr a) ⊆ supp 𝒱 := by
  rw [supp_eq 𝒱]
  show supp (𝔸 := 𝔸) (mk 𝒱.main (𝒱.thr.erase a) 𝒱.lk) ⊆ _
  rw [supp_mk]
  exact Finset.union_subset_union_right
    (Finset.union_subset_union_left (FMap.supp_erase_subset _ _))

end Views

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem₀ Mem : Type} [NomSepAlg 𝔸 Mem₀] [NomSepAlg 𝔸 Mem] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {MR₀ : Machine 𝔸 (S.withView 𝔸) Mem₀} {MR : Machine 𝔸 (S.withView 𝔸) Mem}
  {MB : Beside MR₀ MR} {semR : RSem 𝔸 Mem Fml} {E : XFam 𝔸 S Mem Fml} {W : WExt MB E}
  {Qm : RPostQ 𝔸 Mem Fml X} {Spm : RPostS 𝔸 Mem Fml} {g : Part 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {m m' : Mem₀} {d : WData 𝔸 S Mem Fml X} {z : Part 𝔸 Mem Fml}

theorem Good.proof_supp_thr (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸}
    (hi : i ∈ σ.threads) : supp (𝔸 := 𝔸) i ⊆ D := by
  cases i with
  | inl a =>
    rw [supp_inl, supp_name]
    exact Finset.singleton_subset_iff.2 (h.thrD (St.inl_mem_threads.1 hi))
  | inr u =>
    rw [supp_inr, Std.supp_punit]
    exact Finset.empty_subset _

theorem Good.proof_node (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸}
    {k : (thrSig 𝔸 S).Kind} {v' : (thrSig 𝔸 S).Arg k}
    {κ' : (thrSig 𝔸 S).Ret k → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node (⟨k, v'⟩ : (thrSig 𝔸 S).Act) κ')) :
    i ∈ σ.threads ∧ ∃ (v : (thrSigF 𝔸 Fml S).Arg k)
      (κ : (thrSigF 𝔸 Fml S).Ret k → Tree (thrSigF 𝔸 Fml S).R X),
      d.ct i = Tree.node (⟨k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ ∧
        thrSigF.forgetArg 𝔸 Fml S k v = v' ∧ κ' = fun r => Tree.forget (κ r) :=
  ⟨St.mem_threads.2 ⟨_, ht⟩, Tree.forget_eq_node (h.tree i _ ht).symm⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 Mem] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem proof_wpostQ_mono (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂) (i : Thr 𝔸) (D₁ D₂ : Finset 𝔸)
    (hD : D₁ ⊆ D₂) : wpostQ Qm i D₁ ⊆ wpostQ Qm i D₂ := by
  cases i with
  | inl a => exact subset_rfl
  | inr u => exact hQm D₁ D₂ hD

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 Mem] [Nominal 𝔸 Fml]
  [Nominal 𝔸 X] in
theorem WData.proof_postS_mono (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) (d : WData 𝔸 S Mem Fml X)
    (i : Thr 𝔸) (D₁ D₂ : Finset 𝔸) (hD : D₁ ⊆ D₂) :
    d.postS semR Spm i D₁ ⊆ d.postS semR Spm i D₂ := by
  cases i with
  | inl a => exact subset_rfl
  | inr u => exact hSpm D₁ D₂ hD

theorem Good.proof_weaken_thr (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) (hD : D ⊆ D') {j : Thr 𝔸} (hj : j ∈ σ.threads) :
    RSafeX MR semR E (wpostQ Qm j) (d.postS semR Spm j) D' (𝒱.view j) (d.ct j) (d.pt j) :=
  (h.safe j hj).weaken hD (proof_wpostQ_mono hQm j) (d.proof_postS_mono hSpm j)

theorem Good.proof_thr_step (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸} (hi : i ∈ σ.threads)
    {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' x' : Part 𝔸 Mem Fml} {zm' : Mem} {V' : RA.View 𝔸}
    (hD : D ⊆ D')
    (hprod : BigJoin (((d.setThr i c' p').setX x').part g) (wslots σ) (zm', z.2))
    (hInv : W.Inv x' zm') (hmem : MB.mem zm' = m')
    (hsafe : RSafeX MR semR E (wpostQ Qm i) (d.postS semR Spm i) D' V' c' p')
    (hz : supp (𝔸 := 𝔸) zm' ⊆ D') (hV : supp (𝔸 := 𝔸) V' ⊆ D') :
    Good MB semR W Qm Spm g D' (σ.setTree i (Tree.forget c')) (𝒱.setView i V') m'
      ((d.setThr i c' p').setX x') (zm', z.2) where
  prod := by
    rw [wslots_congr (St.threads_setTree σ i _) (St.lk_setTree σ i _)]
    exact hprod
  mem := hmem
  ext := hInv
  tree j tr hj := by
    by_cases e : j = i
    · subst e
      rw [St.tree_setTree_self hi ⟨D', Tree.forget_supports hsafe.supports⟩] at hj
      obtain rfl := Option.some.inj hj
      simp [WData.setThr, WData.setX]
    · rw [St.tree_setTree_of_ne e] at hj
      have := h.tree j tr hj
      simpa [WData.setThr, WData.setX, Function.update_of_ne e] using this
  safe j hj := by
    rw [St.threads_setTree] at hj
    rw [show ((d.setThr i c' p').setX x').postS semR Spm = d.postS semR Spm from rfl]
    by_cases e : j = i
    · subst e
      rw [Views.view_setView_self]
      simpa [WData.setThr, WData.setX] using hsafe
    · rw [Views.view_setView_of_ne _ e]
      have := h.proof_weaken_thr hQm hSpm hD hj
      simpa [WData.setThr, WData.setX, Function.update_of_ne e] using this
  hdls a := by
    rw [St.mode_setTree]
    exact h.hdls a
  cells ℓ := by
    rw [St.lk_setTree]
    exact h.cells ℓ
  free ℓ hl := by
    rw [St.lk_setTree] at hl
    rw [Views.lock_setView]
    exact h.free ℓ hl
  held ℓ hl := by
    rw [St.lk_setTree] at hl
    exact h.held ℓ hl
  thrD := by
    rw [St.thr_dom_setTree]
    exact h.thrD.trans hD
  zD := by
    have e : supp (𝔸 := 𝔸) ((zm', z.2) : Part 𝔸 Mem Fml) = supp zm' ∪ supp z.2 := supp_prod _ _
    have e' : supp (𝔸 := 𝔸) z = supp z.1 ∪ supp z.2 := supp_prod z.1 z.2
    rw [e]
    exact Finset.union_subset hz
      ((Finset.subset_union_right.trans (le_of_eq e'.symm)).trans (h.zD.trans hD))
  vD := (Views.proof_supp_setView_subset 𝒱 i V').trans
    (Finset.union_subset (Finset.union_subset (h.vD.trans hD) hV) ((h.proof_supp_thr hi).trans hD))

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem proof_supp_act_of_supports {S' : ActSig.{0}} [∀ k, Nominal 𝔸 (S'.Arg k)]
    [∀ k, Nominal 𝔸 (S'.Ret k)] [Infinite 𝔸] {s : Finset 𝔸} {a : S'.Act}
    {κ : S'.R a → Tree S'.R X} (h : Supports (↑s : Set 𝔸) (Tree.node a κ)) :
    supp (𝔸 := 𝔸) a.arg ⊆ s := by
  rw [← ActSig.supp_act]
  refine supp_subset fun π hπ => ?_
  have := h π hπ
  rw [Tree.smul_node] at this
  exact Tree.node_act_inj this

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_xOld_of_none {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} (hk : E k = none) :
    XOld E (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) := fun k₁ v₁ κ₁ e => by
  have := Tree.node_act_inj e
  cases this
  exact hk

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_xOld_of_thr {k : ThrKind} {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} :
    XOld E (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) := fun k₁ v₁ κ₁ e => by
  have := Tree.node_act_inj e
  cases this

theorem Good.proof_not_fault_base (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸} {k : S.Kind}
    {v : S.Arg k} {κ' : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ')) :
    MR₀.step (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act) m ≠ none := by
  obtain ⟨hi, v₁, κ, hc, hv, rfl⟩ := h.proof_node ht
  have hv' : v₁ = v := hv
  subst hv'
  have hs := h.safe i hi
  rw [hc] at hs
  obtain ⟨G, hG, hj⟩ := h.prod.take (thr_mem_wslots.2 hi)
  rw [← h.mem]
  cases hk : E k with
  | none => exact MB.fault ((hs.unfold.old (proof_xOld_of_none hk)).base k v₁ κ rfl G.1 z.1 hj.1).1
  | some C =>
    obtain ⟨e, he, hxe⟩ := hG.take (Finset.mem_erase.2 ⟨by simp, ext_mem_wslots⟩)
    exact (W.extra hk h.ext hxe hj h.zD hs.supp_view (proof_supp_act_of_supports hs.supports)
      (hs.unfold.extra k v₁ κ C rfl hk)).1

theorem Good.proof_step_base (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸} {k : S.Kind} {v : S.Arg k}
    {κ' : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X} {B : Finset 𝔸} {b : S.Ret k}
    {V' : RA.View 𝔸} (ht : σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ'))
    (hstep : MR₀.ActStep (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act) m B (b, V') m')
    (hB : Disjoint B D) :
    ∃ D' d' z', D ⊆ D' ∧
      Good MB semR W Qm Spm g D' (σ.setTree i (κ' b)) (𝒱.setView i V') m' d' z' := by
  obtain ⟨hi, v₁, κ, hc, hv, rfl⟩ := h.proof_node ht
  have hv' : v₁ = v := hv
  subst hv'
  have hs := h.safe i hi
  rw [hc] at hs
  obtain ⟨G, hG, hj⟩ := h.prod.take (thr_mem_wslots.2 hi)
  rw [← h.mem] at hstep
  have ez : supp (𝔸 := 𝔸) z = supp z.1 ∪ supp z.2 := supp_prod z.1 z.2
  cases hk : E k with
  | none =>
    obtain ⟨zm', hs', hm'⟩ := MB.step hstep
      (hB.mono_right ((Finset.subset_union_left.trans (le_of_eq ez.symm)).trans h.zD))
    obtain ⟨p', hj', hr⟩ :=
      ((hs.unfold.old (proof_xOld_of_none hk)).base k v₁ κ rfl G.1 z.1 hj.1).2 B b V' zm' hs' hB
    have e1 : supp (𝔸 := 𝔸) (((b, V'), zm') : (S.Ret k × RA.View 𝔸) × Mem) =
        supp b ∪ supp V' ∪ supp zm' := by
      rw [supp_prod, supp_prod]
    refine ⟨_, _, _, Finset.subset_union_left.trans Finset.subset_union_left,
      h.proof_thr_step hQm hSpm hi (c' := κ b) (p' := (p', (d.pt i).2)) (x' := d.x)
        (Finset.subset_union_left.trans Finset.subset_union_left) ?_ (W.base hk h.ext hs') hm' hr
        ?_ ?_⟩
    · rw [show (d.setThr i (κ b) (p', (d.pt i).2)).setX d.x = d.setThr i (κ b) (p', (d.pt i).2)
        from rfl, WData.part_setThr]
      exact BigJoin.replace (thr_mem_wslots.2 hi) hG ⟨hj', hj.2⟩
    · rw [e1]
      exact Finset.subset_union_right.trans Finset.subset_union_right
    · rw [e1]
      exact (Finset.subset_union_right.trans Finset.subset_union_left).trans
        Finset.subset_union_right
  | some C =>
    obtain ⟨e, he, hxe⟩ := hG.take (Finset.mem_erase.2 ⟨by simp, ext_mem_wslots⟩)
    obtain ⟨D', p', x', Gx', zm', hD, hK, hx', hp', hm', hInv, hz, hV⟩ :=
      (W.extra hk h.ext hxe hj h.zD hs.supp_view (proof_supp_act_of_supports hs.supports)
      (hs.unfold.extra k v₁ κ C rfl hk)).2 B b V' m'
        hstep hB
    refine ⟨D', _, _, hD, h.proof_thr_step hQm hSpm hi (c' := κ b) (p' := p') (x' := x') hD ?_ hInv hm'
      hK hz hV⟩
    rw [WData.part_setX, WData.part_setThr,
      Function.update_comm (show WSlot.thr i ≠ WSlot.ext by simp)]
    exact BigJoin.keep2 (thr_mem_wslots.2 hi) ext_mem_wslots (by simp) he hx' hp'

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_supp_hdls_subset (z : Part 𝔸 Mem Fml) : supp (𝔸 := 𝔸) z.2.1 ⊆ supp z := by
  have e : supp (𝔸 := 𝔸) z = supp z.1 ∪ (supp z.2.1 ∪ (supp z.2.2.1 ∪ supp z.2.2.2)) := by
    show supp (𝔸 := 𝔸) ((z.1, z.2.1, z.2.2.1, z.2.2.2) : Part 𝔸 Mem Fml) = _
    rw [supp_prod, supp_prod, supp_prod]
  rw [e]
  exact Finset.subset_union_left.trans Finset.subset_union_right

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_supp_cells_subset (z : Part 𝔸 Mem Fml) : supp (𝔸 := 𝔸) z.2.2.1 ⊆ supp z := by
  have e : supp (𝔸 := 𝔸) z = supp z.1 ∪ (supp z.2.1 ∪ (supp z.2.2.1 ∪ supp z.2.2.2)) := by
    show supp (𝔸 := 𝔸) ((z.1, z.2.1, z.2.2.1, z.2.2.2) : Part 𝔸 Mem Fml) = _
    rw [supp_prod, supp_prod, supp_prod]
  rw [e]
  exact (Finset.subset_union_left.trans Finset.subset_union_right).trans
    Finset.subset_union_right

private theorem join_xchg {L : Type} [SepAlg L] {a f af b w : L} (h1 : Join a f af)
    (h2 : Join af b w) : ∃ ab, Join a b ab ∧ Join ab f w := by
  obtain ⟨fb, h3, h4⟩ := join_assoc h1 h2
  exact join_assoc' h4 (join_comm h3)

theorem Good.proof_tree_setTree (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸}
    (hi : i ∈ σ.threads) {c' : Tree (thrSigF 𝔸 Fml S).R X} (hsup : Supports (↑D' : Set 𝔸) c')
    (j : Thr 𝔸) (tr : Tree (thrSig 𝔸 S).R X)
    (hj : (σ.setTree i (Tree.forget c')).tree j = some tr) :
    tr = Tree.forget (Function.update d.ct i c' j) := by
  by_cases e : j = i
  · subst e
    rw [St.tree_setTree_self hi ⟨D', Tree.forget_supports hsup⟩] at hj
    obtain rfl := Option.some.inj hj
    rw [Function.update_self]
  · rw [St.tree_setTree_of_ne e] at hj
    rw [Function.update_of_ne e]
    exact h.tree j tr hj

theorem Good.proof_safe_setTree (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸} (hD : D ⊆ D')
    {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' : Part 𝔸 Mem Fml} {V' : RA.View 𝔸}
    (hsafe : RSafeX MR semR E (wpostQ Qm i) (d.postS semR Spm i) D' V' c' p') (j : Thr 𝔸)
    (hj : j ∈ σ.threads) :
    RSafeX MR semR E (wpostQ Qm j) (d.postS semR Spm j) D' ((𝒱.setView i V').view j)
      (Function.update d.ct i c' j) (Function.update d.pt i p' j) := by
  by_cases e : j = i
  · subst e
    rw [Views.view_setView_self, Function.update_self, Function.update_self]
    exact hsafe
  · rw [Views.view_setView_of_ne _ e, Function.update_of_ne e, Function.update_of_ne e]
    exact h.proof_weaken_thr hQm hSpm hD hj

theorem Good.proof_safe_thr (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸} (hD : D ⊆ D')
    {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' : Part 𝔸 Mem Fml} {V' : RA.View 𝔸} {𝒱' : Views 𝔸}
    (hsafe : RSafeX MR semR E (wpostQ Qm i) (d.postS semR Spm i) D' V' c' p')
    (hvi : 𝒱'.view i = V') (j : Thr 𝔸) (hvo : j ≠ i → 𝒱'.view j = 𝒱.view j)
    (hj : j ∈ σ.threads) :
    RSafeX MR semR E (wpostQ Qm j) (d.postS semR Spm j) D' (𝒱'.view j)
      (Function.update d.ct i c' j) (Function.update d.pt i p' j) := by
  by_cases e : j = i
  · subst e
    rw [hvi, Function.update_self, Function.update_self]
    exact hsafe
  · rw [hvo e, Function.update_of_ne e, Function.update_of_ne e]
    exact h.proof_weaken_thr hQm hSpm hD hj

theorem Good.proof_of_hdl (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {a : 𝔸} {Qf : Fml}
    (hz : z.2.1.val a = some ⟨Qf⟩) : σ.mode a = some ThrMode.joinable ∧ d.qf a = Qf := by
  have := h.hdls a
  rw [hz] at this
  by_cases hm : σ.mode a = some ThrMode.joinable
  · rw [ite_eq_left hm] at this
    exact ⟨hm, (congrArg Excl.val (Option.some.inj this)).symm⟩
  · rw [ite_eq_right hm] at this
    cases this

theorem Good.proof_lkD (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) : σ.lk.dom ⊆ D := fun ℓ hl => by
  obtain ⟨s, hs⟩ := FMap.mem_dom_iff.1 hl
  have := h.cells ℓ
  rw [hs] at this
  exact h.zD (proof_supp_cells_subset z (FMap.dom_subset_supp _ (FMap.mem_dom_of_eq_some this)))

theorem Good.proof_of_ended (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {a : 𝔸}
    {t : Tree (thrSig 𝔸 S).R X} (ht : σ.tree (Sum.inl a) = some t) (he : Ended t) :
    d.pt (Sum.inl a) ∈ semR (d.qf a) (𝒱.view (Sum.inl a)) := by
  have hca := h.tree _ t ht
  have hsa := h.safe _ (St.mem_threads.2 ⟨t, ht⟩)
  rcases he with ⟨x, rfl⟩ | ⟨κs, rfl⟩
  · rw [Tree.forget_eq_ret hca.symm] at hsa
    exact ((rSafeX_ret_iff.1 hsa).2.2 : _ ∈ (∅ : Set _)).elim
  · obtain ⟨v, κ₂, hc, -, -⟩ := Tree.forget_eq_node hca.symm
    rw [hc] at hsa
    exact (hsa.unfold.old proof_xOld_of_thr).stop κ₂ rfl

theorem Good.proof_step_fork (hW1 : NomSepAlg.W1 𝔸 Mem) (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸}
    {κ' : (thrSig 𝔸 S).R ⟨.inr .fork, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X} {a : 𝔸}
    (ht : σ.tree i = some (Tree.node ⟨.inr .fork, PUnit.unit⟩ κ')) (ha : a ∉ D) :
    ∃ D' d' z', D ⊆ D' ∧ Good MB semR W Qm Spm g D'
      ((σ.setTree i (κ' (Sum.inl a))).addThr a (κ' (Sum.inr PUnit.unit)))
      (𝒱.setView (Sum.inl a) (𝒱.view i)) m d' z' := by
  obtain ⟨hi, v₁, κ, hc, -, rfl⟩ := h.proof_node ht
  obtain ⟨P, Qf⟩ : Fml × Fml := v₁
  have hs := h.safe i hi
  rw [hc] at hs
  obtain ⟨-, pc, pp, hpc, hjp, hch⟩ := (hs.unfold.old proof_xOld_of_thr).fork P Qf κ rfl
  obtain ⟨hchild, hpar⟩ := hch a ha
  obtain ⟨G, hG, hj⟩ := h.prod.take (thr_mem_wslots.2 hi)
  have haz : a ∉ z.2.1.dom := fun h' =>
    ha (h.zD (proof_supp_hdls_subset z (FMap.dom_subset_supp _ h')))
  have hzh := join_hdl_of_not_mem (W := Mem) Qf haz
  obtain ⟨E', hE1, hE2⟩ := join_assoc (join_comm hjp) hj
  obtain ⟨pp', hp1, hp2⟩ := join_xchg hE2 hzh
  have hat : a ∉ σ.thr.dom := fun h' => ha (h.thrD h')
  have hia : i ≠ Sum.inl a := fun e => hat (St.inl_mem_threads.1 (e ▸ hi))
  have hsQ : supp (𝔸 := 𝔸) Qf ⊆ D := by
    have h1 := proof_supp_act_of_supports hs.supports
    have h2 : supp (𝔸 := 𝔸) ((P, Qf) : Fml × Fml) ⊆ D := h1
    rw [supp_prod] at h2
    exact Finset.subset_union_right.trans h2
  have hDD : D ⊆ insert a D := Finset.subset_insert a D
  have hpar' := hpar pp' hp1
  refine ⟨insert a D,
    { d with
      ct := Function.update (Function.update d.ct i (κ (Sum.inl a))) (Sum.inl a)
        (κ (Sum.inr PUnit.unit))
      pt := Function.update (Function.update d.pt i pp') (Sum.inl a) pc
      qf := Function.update d.qf a Qf },
    (z.1, z.2.1.insert a ⟨Qf⟩, z.2.2), hDD, ?_⟩
  have hpostS : ∀ j : Thr 𝔸, j ≠ Sum.inl a →
      WData.postS (S := S) (X := X)
        { d with
          ct := Function.update (Function.update d.ct i (κ (Sum.inl a))) (Sum.inl a)
            (κ (Sum.inr PUnit.unit))
          pt := Function.update (Function.update d.pt i pp') (Sum.inl a) pc
          qf := Function.update d.qf a Qf } semR Spm j = d.postS semR Spm j := by
    intro j hj
    cases j with
    | inl b =>
      show stopPost semR (Function.update d.qf a Qf b) = stopPost semR (d.qf b)
      rw [Function.update_of_ne fun e => hj (congrArg Sum.inl e)]
    | inr u => rfl
  exact
    { prod := by
        have e1 : wslots ((σ.setTree i (Tree.forget (κ (Sum.inl a)))).addThr a
            (Tree.forget (κ (Sum.inr PUnit.unit)))) =
            insert (WSlot.thr (Sum.inl a)) (wslots σ) := by
          unfold wslots
          rw [St.threads_addThr, St.lk_addThr, St.threads_setTree, St.lk_setTree,
            Finset.image_insert]
          ext s
          simp only [Finset.mem_insert, Finset.mem_union]
          tauto
        rw [e1]
        have e2 : WData.part (S := S) (X := X)
            { d with
              ct := Function.update (Function.update d.ct i (κ (Sum.inl a))) (Sum.inl a)
                (κ (Sum.inr PUnit.unit))
              pt := Function.update (Function.update d.pt i pp') (Sum.inl a) pc
              qf := Function.update d.qf a Qf } g =
            Function.update (Function.update (d.part g) (.thr (Sum.inl a)) pc) (.thr i) pp' := by
          funext s
          cases s with
          | thr j =>
            show Function.update (Function.update d.pt i pp') (Sum.inl a) pc j = _
            by_cases ej : j = Sum.inl a
            · subst ej
              rw [Function.update_self, Function.update_of_ne (fun e => hia (WSlot.thr.inj e).symm),
                Function.update_self]
            · by_cases ei : j = i
              · subst ei
                rw [Function.update_of_ne ej, Function.update_self, Function.update_self]
              · rw [Function.update_of_ne ej, Function.update_of_ne ei,
                  Function.update_of_ne (fun e => ei (WSlot.thr.inj e)),
                  Function.update_of_ne (fun e => ej (WSlot.thr.inj e))]
                rfl
          | lock ℓ => rfl
          | ext => rfl
          | env => rfl
        rw [e2]
        exact BigJoin.add2 (thr_mem_wslots.2 hi)
          (fun h' => hat (St.inl_mem_threads.1 (thr_mem_wslots.1 h'))) hG hE1 hp2
      mem := h.mem
      ext := h.ext
      tree := fun j tr hj => by
        by_cases ej : j = Sum.inl a
        · subst ej
          rw [St.tree_addThr_self _ a
            ⟨insert a D, Tree.forget_supports hchild.supports⟩] at hj
          obtain rfl := Option.some.inj hj
          dsimp only
          rw [Function.update_self]
        · rw [St.tree_addThr_of_ne ej] at hj
          dsimp only
          rw [Function.update_of_ne ej]
          exact h.proof_tree_setTree hi hpar'.supports j tr hj
      safe := fun j hj => by
        rw [St.threads_addThr, St.threads_setTree, Finset.mem_insert] at hj
        by_cases ej : j = Sum.inl a
        · subst ej
          rw [Views.view_setView_self]
          show RSafeX MR semR E (fun _ => ∅) (stopPost semR (Function.update d.qf a Qf a))
            (insert a D) (𝒱.view i) _ _
          dsimp only
          rw [Function.update_self, Function.update_self, Function.update_self]
          exact hchild
        · rw [hpostS j ej, Views.view_setView_of_ne _ ej]
          dsimp only
          rw [Function.update_of_ne ej, Function.update_of_ne ej]
          have := h.proof_safe_setTree hQm hSpm hDD (V' := 𝒱.view i) hpar' j (hj.resolve_left ej)
          by_cases ei : j = i
          · subst ei
            rwa [Views.view_setView_self] at this
          · rwa [Views.view_setView_of_ne _ ei] at this
      hdls := fun b => by
        show (z.2.1.insert a ⟨Qf⟩).val b = _
        by_cases eb : b = a
        · subst eb
          rw [FMap.val_insert_self, St.mode_addThr_self, ite_eq_left rfl]
          show _ = some (⟨Function.update d.qf b Qf b⟩ : Excl Fml)
          rw [Function.update_self]
        · rw [FMap.val_insert_of_ne _ eb, St.mode_addThr_of_ne eb, St.mode_setTree, h.hdls b]
          show _ = if _ then some (⟨Function.update d.qf a Qf b⟩ : Excl Fml) else none
          rw [Function.update_of_ne eb]
      cells := fun ℓ => by
        rw [St.lk_addThr, St.lk_setTree]
        exact h.cells ℓ
      free := fun ℓ hl => by
        rw [St.lk_addThr, St.lk_setTree] at hl
        rw [Views.lock_setView]
        exact h.free ℓ hl
      held := fun ℓ hl => by
        rw [St.lk_addThr, St.lk_setTree] at hl
        exact h.held ℓ hl
      thrD := by
        rw [St.thr_dom_addThr, St.thr_dom_setTree]
        exact Finset.insert_subset_insert a h.thrD
      zD := by
        rw [part_W1 hW1 _ _ _ hzh, supp_hdl]
        exact Finset.union_subset (h.zD.trans hDD) (Finset.insert_subset_insert a hsQ)
      vD := by
        refine (Views.proof_supp_setView_subset 𝒱 (Sum.inl a) (𝒱.view i)).trans ?_
        rw [supp_inl, supp_name]
        exact Finset.union_subset (Finset.union_subset (h.vD.trans hDD)
          (((Views.supp_view_subset 𝒱 i).trans h.vD).trans hDD))
          (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a D)) }

theorem Good.proof_step_join (hW1 : NomSepAlg.W1 𝔸 Mem) (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸} {a : 𝔸}
    {κ' : (thrSig 𝔸 S).R ⟨.inr .join, a⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .join, a⟩ κ')) (hr : σ.JoinReady a) :
    ∃ D' d' z', D ⊆ D' ∧ Good MB semR W Qm Spm g D'
      ((σ.setTree i (κ' PUnit.unit)).dropThr a)
      ((𝒱.setView i (𝒱.view i ⊔ 𝒱.view (Sum.inl a))).dropThr a) m d' z' := by
  obtain ⟨hi, v₁, κ, hc, hv, rfl⟩ := h.proof_node ht
  have hv' : a = v₁ := hv.symm
  subst hv'
  have hs := h.safe i hi
  rw [hc] at hs
  obtain ⟨Qf, p₀, hjp, hgo⟩ := (hs.unfold.old proof_xOld_of_thr).join a κ rfl
  obtain ⟨t, hta, hend⟩ := hr
  have hat : Sum.inl a ∈ σ.threads := St.inl_mem_threads.2 (FMap.mem_dom_of_eq_some hta)
  have htree : σ.tree (Sum.inl a) = some t.1 := by rw [St.tree_inl, hta]; rfl
  have hia : i ≠ Sum.inl a := by
    rintro rfl
    rw [htree] at ht
    have e := Option.some.inj ht
    rcases hend with ⟨x, hx⟩ | ⟨κs, hκ⟩
    · exact Tree.ret_ne_node _ _ _ (hx.symm.trans e)
    · have := Tree.node_act_inj (hκ.symm.trans e)
      cases this
  have hpa := h.proof_of_ended htree hend
  obtain ⟨e, E, he, hje, -, hjE⟩ := BigJoin.take2 (thr_mem_wslots.2 hi) (thr_mem_wslots.2 hat)
    (fun e => hia (WSlot.thr.inj e)) h.prod
  have hzh : z.2.1.val a = some ⟨Qf⟩ := hdl_sub (Sub.trans ⟨p₀, hjp⟩ ⟨E, join_comm hjE⟩)
  obtain ⟨-, hqf⟩ := h.proof_of_hdl hzh
  rw [hqf] at hpa
  obtain ⟨w, hw1, hw2⟩ := join_assoc (join_comm hjp) hjE
  obtain rfl : w = _ := join_cancel (join_comm hw2) (join_hdl_erase hzh)
  obtain ⟨p', hp1, hp2⟩ := join_assoc' hw1 hje
  have hsafe := hgo _ _ hpa p' hp1
  have hD : D ⊆ D ∪ supp (d.pt (Sum.inl a)) ∪ supp (𝒱.view (Sum.inl a)) :=
    Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨_, d.setThr i (κ PUnit.unit) p', (z.1, z.2.1.erase a, z.2.2), hD, ?_⟩
  exact
    { prod := by
        have e1 : wslots ((σ.setTree i (Tree.forget (κ PUnit.unit))).dropThr a) =
            (wslots σ).erase (WSlot.thr (Sum.inl a)) := by
          unfold wslots
          rw [St.threads_dropThr, St.lk_dropThr, St.threads_setTree, St.lk_setTree]
          ext s
          cases s <;> simp
        rw [e1, WData.part_setThr]
        have := BigJoin.del2 (d.part g (.thr (Sum.inl a))) (thr_mem_wslots.2 hi)
          (fun e => hia (WSlot.thr.inj e)) he hp2
        rwa [Function.update_eq_self] at this
      mem := h.mem
      ext := h.ext
      tree := fun j tr hj => by
        by_cases ej : j = Sum.inl a
        · subst ej
          rw [St.tree_dropThr_self] at hj
          cases hj
        · rw [St.tree_dropThr_of_ne ej] at hj
          exact h.proof_tree_setTree hi hsafe.supports j tr hj
      safe := fun j hj => by
        rw [St.threads_dropThr, St.threads_setTree, Finset.mem_erase] at hj
        rw [Views.view_dropThr_of_ne _ hj.1]
        exact h.proof_safe_thr hQm hSpm hD hsafe (Views.view_setView_self _ _ _) j
          (fun e => Views.view_setView_of_ne _ e _) hj.2
      hdls := fun b => by
        show (z.2.1.erase a).val b = _
        by_cases eb : b = a
        · subst eb
          rw [FMap.val_erase_self, St.mode_dropThr_self, ite_eq_right (by simp)]
        · rw [FMap.val_erase_of_ne _ eb, St.mode_dropThr_of_ne eb, St.mode_setTree]
          exact h.hdls b
      cells := fun ℓ => by
        rw [St.lk_dropThr, St.lk_setTree]
        exact h.cells ℓ
      free := fun ℓ hl => by
        rw [St.lk_dropThr, St.lk_setTree] at hl
        rw [Views.lock_dropThr, Views.lock_setView]
        exact h.free ℓ hl
      held := fun ℓ hl => by
        rw [St.lk_dropThr, St.lk_setTree] at hl
        exact h.held ℓ hl
      thrD := by
        rw [St.thr_dom_dropThr, St.thr_dom_setTree]
        exact (Finset.erase_subset _ _).trans (h.thrD.trans hD)
      zD := by
        have := part_W1 hW1 _ _ _ (join_hdl_erase (W := Mem) hzh)
        exact (Finset.subset_union_left.trans (le_of_eq this.symm)).trans (h.zD.trans hD)
      vD := ((Views.proof_supp_dropThr_subset _ _).trans (Views.proof_supp_setView_subset 𝒱 i _)).trans
        (Finset.union_subset (Finset.union_subset (h.vD.trans hD) hsafe.supp_view)
          ((h.proof_supp_thr hi).trans hD)) }

theorem Good.proof_step_detach (hW1 : NomSepAlg.W1 𝔸 Mem) (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸} {a : 𝔸}
    {κ' : (thrSig 𝔸 S).R ⟨.inr .detach, a⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .detach, a⟩ κ')) (hr : σ.Joinable a) :
    ∃ D' d' z', D ⊆ D' ∧ Good MB semR W Qm Spm g D'
      ((σ.setTree i (κ' PUnit.unit)).detach a) 𝒱 m d' z' := by
  obtain ⟨hi, v₁, κ, hc, hv, rfl⟩ := h.proof_node ht
  have hv' : a = v₁ := hv.symm
  subst hv'
  have hs := h.safe i hi
  rw [hc] at hs
  obtain ⟨Qf, p₀, hjp, -, hsafe⟩ := (hs.unfold.old proof_xOld_of_thr).detach a κ rfl
  obtain ⟨t, hta⟩ := hr
  obtain ⟨G, hG, hj⟩ := h.prod.take (thr_mem_wslots.2 hi)
  have hzh : z.2.1.val a = some ⟨Qf⟩ := hdl_sub (Sub.trans ⟨p₀, hjp⟩ ⟨G, join_comm hj⟩)
  obtain ⟨w, hw1, hw2⟩ := join_assoc (join_comm hjp) hj
  obtain rfl : w = _ := join_cancel (join_comm hw2) (join_hdl_erase hzh)
  refine ⟨D, d.setThr i (κ PUnit.unit) p₀, (z.1, z.2.1.erase a, z.2.2), subset_rfl, ?_⟩
  exact
    { prod := by
        rw [wslots_congr ((St.threads_detach _ _).trans (St.threads_setTree σ i _))
          ((St.lk_detach _ _).trans (St.lk_setTree σ i _)), WData.part_setThr]
        exact BigJoin.replace (thr_mem_wslots.2 hi) hG hw1
      mem := h.mem
      ext := h.ext
      tree := fun j tr hj => by
        rw [St.tree_detach] at hj
        exact h.proof_tree_setTree hi hsafe.supports j tr hj
      safe := fun j hj => by
        rw [St.threads_detach, St.threads_setTree] at hj
        exact h.proof_safe_thr hQm hSpm subset_rfl hsafe rfl j (fun _ => rfl) hj
      hdls := fun b => by
        show (z.2.1.erase a).val b = _
        by_cases eb : b = a
        · subst eb
          rw [FMap.val_erase_self, St.mode_detach_self
            (by rw [St.thr_dom_setTree]; exact FMap.mem_dom_of_eq_some hta), ite_eq_right (by simp)]
        · rw [FMap.val_erase_of_ne _ eb, St.mode_detach_of_ne eb, St.mode_setTree]
          exact h.hdls b
      cells := fun ℓ => by
        rw [St.lk_detach, St.lk_setTree]
        exact h.cells ℓ
      free := fun ℓ hl => by
        rw [St.lk_detach, St.lk_setTree] at hl
        exact h.free ℓ hl
      held := fun ℓ hl => by
        rw [St.lk_detach, St.lk_setTree] at hl
        exact h.held ℓ hl
      thrD := by
        rw [St.thr_dom_detach, St.thr_dom_setTree]
        exact h.thrD
      zD := by
        have := part_W1 hW1 _ _ _ (join_hdl_erase (W := Mem) hzh)
        exact (Finset.subset_union_left.trans (le_of_eq this.symm)).trans h.zD
      vD := h.vD }

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_supp_cell_flip (hW1 : NomSepAlg.W1 𝔸 Mem) {ℓ : 𝔸} {c c' : LCell Fml}
    {e z z' : Part 𝔸 Mem Fml} (hj : Join e (SSA.cell Mem ℓ c) z) (hj' : Join e (SSA.cell Mem ℓ c') z')
    (hc : c'.fml = c.fml) : supp (𝔸 := 𝔸) z' = supp z := by
  rw [part_W1 hW1 _ _ _ hj, part_W1 hW1 _ _ _ hj', SSA.supp_cell, SSA.supp_cell, hc]

theorem Good.proof_step_newlock (hW1 : NomSepAlg.W1 𝔸 Mem) (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸}
    {κ' : (thrSig 𝔸 S).R ⟨.inr .newlock, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X} {ℓ : 𝔸}
    (ht : σ.tree i = some (Tree.node ⟨.inr .newlock, PUnit.unit⟩ κ')) (hℓ : ℓ ∉ D) :
    ∃ D' d' z', D ⊆ D' ∧ Good MB semR W Qm Spm g D'
      ((σ.setTree i (κ' ℓ)).setLock ℓ LockSt.free) (𝒱.setLock ℓ (𝒱.view i)) m d' z' := by
  obtain ⟨hi, v₁, κ, hc, -, rfl⟩ := h.proof_node ht
  obtain ⟨Rf, rfl⟩ : ∃ Rf : Fml, Rf = v₁ := ⟨v₁, rfl⟩
  have hs := h.safe i hi
  rw [hc] at hs
  obtain ⟨-, pR, p₀, hpR, hjp, hgo⟩ := (hs.unfold.old proof_xOld_of_thr).newlock Rf κ rfl
  obtain ⟨G, hG, hj⟩ := h.prod.take (thr_mem_wslots.2 hi)
  have hℓz : ℓ ∉ z.2.2.1.dom := fun h' =>
    hℓ (h.zD (proof_supp_cells_subset z (FMap.dom_subset_supp _ h')))
  have hzc := join_cell_of_not_mem (W := Mem) (LCell.full false Rf) hℓz
  obtain ⟨E', hE1, hE2⟩ := join_assoc (join_comm hjp) hj
  obtain ⟨pp', hp1, hp2⟩ := join_xchg hE2 hzc
  have hsafe := hgo ℓ hℓ pp' hp1
  have hℓσ : ℓ ∉ σ.lk.dom := fun h' => hℓ (h.proof_lkD h')
  have hsR : supp (𝔸 := 𝔸) Rf ⊆ D := proof_supp_act_of_supports hs.supports
  have hDD : D ⊆ insert ℓ D := Finset.subset_insert ℓ D
  refine ⟨insert ℓ D, ((d.setThr i (κ ℓ) pp').setLp ℓ pR).setLf ℓ Rf,
    (z.1, z.2.1, z.2.2.1.insert ℓ (LCell.full false Rf), z.2.2.2), hDD, ?_⟩
  exact
    { prod := by
        have e1 : wslots ((σ.setTree i (Tree.forget (κ ℓ))).setLock ℓ LockSt.free) =
            insert (WSlot.lock ℓ) (wslots σ) := by
          unfold wslots
          rw [St.threads_setLock, St.lk_setLock, St.threads_setTree, St.lk_setTree,
            FMap.dom_insert, Finset.image_insert]
          ext s
          simp only [Finset.mem_insert, Finset.mem_union]
          tauto
        rw [e1]
        show BigJoin (((d.setThr i (κ ℓ) pp').setLp ℓ pR).part g) _ _
        rw [WData.part_setLp, WData.part_setThr,
          Function.update_comm (show WSlot.thr i ≠ WSlot.lock ℓ by simp)]
        exact BigJoin.add2 (thr_mem_wslots.2 hi) (fun h' => hℓσ (lock_mem_wslots.1 h')) hG hE1 hp2
      mem := h.mem
      ext := h.ext
      tree := fun j tr hj => by
        rw [St.tree_setLock] at hj
        exact h.proof_tree_setTree hi hsafe.supports j tr hj
      safe := fun j hj => by
        rw [St.threads_setLock, St.threads_setTree] at hj
        exact h.proof_safe_thr hQm hSpm hDD hsafe (Views.view_setLock _ _ _ _) j
          (fun _ => Views.view_setLock _ _ _ _) hj
      hdls := fun b => by
        rw [St.mode_setLock, St.mode_setTree]
        exact h.hdls b
      cells := fun ℓ' => by
        rw [St.lk_setLock, St.lk_setTree]
        show (z.2.2.1.insert ℓ (LCell.full false Rf)).val ℓ' =
          ((σ.lk.insert ℓ LockSt.free).val ℓ').map fun s =>
            LCell.full s.heldB (Function.update d.lf ℓ Rf ℓ')
        by_cases e : ℓ' = ℓ
        · subst e
          rw [FMap.val_insert_self, FMap.val_insert_self, Function.update_self]
          rfl
        · rw [FMap.val_insert_of_ne _ e, FMap.val_insert_of_ne _ e, Function.update_of_ne e]
          exact h.cells ℓ'
      free := fun ℓ' hl => by
        rw [St.lk_setLock, St.lk_setTree] at hl
        show Function.update d.lp ℓ pR ℓ' ∈ semR (Function.update d.lf ℓ Rf ℓ') _
        by_cases e : ℓ' = ℓ
        · subst e
          rw [Function.update_self, Function.update_self, Views.lock_setLock_self]
          exact hpR
        · rw [FMap.val_insert_of_ne _ e] at hl
          rw [Function.update_of_ne e, Function.update_of_ne e, Views.lock_setLock_of_ne _ e]
          exact h.free ℓ' hl
      held := fun ℓ' hl => by
        rw [St.lk_setLock, St.lk_setTree] at hl
        show Function.update d.lp ℓ pR ℓ' = emp
        by_cases e : ℓ' = ℓ
        · subst e
          rw [FMap.val_insert_self] at hl
          cases hl
        · rw [FMap.val_insert_of_ne _ e] at hl
          rw [Function.update_of_ne e]
          exact h.held ℓ' hl
      thrD := by
        rw [St.thr_setLock, St.thr_dom_setTree]
        exact h.thrD.trans hDD
      zD := by
        rw [part_W1 hW1 _ _ _ hzc, supp_cell]
        exact Finset.union_subset (h.zD.trans hDD) (Finset.insert_subset_insert ℓ hsR)
      vD := (Views.proof_supp_setLock_subset 𝒱 ℓ _).trans (Finset.insert_subset_insert ℓ
        (Finset.union_subset h.vD ((Views.supp_view_subset 𝒱 i).trans h.vD))) }

theorem Good.proof_cell_of (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {ℓ : 𝔸} {s : LockSt}
    (hl : σ.lk.val ℓ = some s) : z.2.2.1.val ℓ = some (LCell.full s.heldB (d.lf ℓ)) := by
  rw [h.cells ℓ, hl]
  rfl

theorem Good.proof_step_acquire (hW1 : NomSepAlg.W1 𝔸 Mem) (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸} {ℓ : 𝔸}
    {κ' : (thrSig 𝔸 S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ'))
    (hfree : σ.lk.val ℓ = some LockSt.free) :
    ∃ D' d' z', D ⊆ D' ∧ Good MB semR W Qm Spm g D'
      ((σ.setTree i (κ' PUnit.unit)).setLock ℓ LockSt.held)
      ((𝒱.setView i (𝒱.view i ⊔ 𝒱.lock ℓ)).dropLock ℓ) m d' z' := by
  obtain ⟨hi, v₁, κ, hc, hv, rfl⟩ := h.proof_node ht
  have hv' : ℓ = v₁ := hv.symm
  subst hv'
  have hs := h.safe i hi
  rw [hc] at hs
  obtain ⟨cl, p₀, hcl, hjp, hgo⟩ := (hs.unfold.old proof_xOld_of_thr).acquire ℓ κ rfl
  have hℓd : ℓ ∈ σ.lk.dom := FMap.mem_dom_of_eq_some hfree
  obtain ⟨e, E, he, hje, -, hjE⟩ := BigJoin.take2 (thr_mem_wslots.2 hi) (lock_mem_wslots.2 hℓd)
    (by simp) h.prod
  have hz : z.2.2.1.val ℓ = some (LCell.full false (d.lf ℓ)) := h.proof_cell_of hfree
  obtain ⟨hfml, -⟩ := cell_sub_full (Sub.trans ⟨p₀, hjp⟩ ⟨E, join_comm hjE⟩) hz
  have hpR : d.lp ℓ ∈ semR cl.fml (𝒱.lock ℓ) := by
    rw [hfml]
    exact h.free ℓ hfree
  obtain ⟨ab, hab1, hab2⟩ := join_xchg hjp hjE
  have hfl := cell_flip hab2 hz (Or.inr rfl) true
  obtain ⟨p₁, hp1, hp1'⟩ := join_xchg hab1 hfl
  obtain ⟨p', hp2, hp2'⟩ := join_assoc' hp1' hje
  have hsafe := hgo _ _ hpR p₁ p' hp1 hp2
  have hD : D ⊆ D ∪ supp (d.lp ℓ) ∪ supp (𝒱.lock ℓ) :=
    Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨_, (d.setThr i (κ PUnit.unit) p').setLp ℓ emp,
    (z.1, z.2.1, z.2.2.1.insert ℓ (LCell.full true (d.lf ℓ)), z.2.2.2), hD, ?_⟩
  exact
    { prod := by
        have e1 : wslots ((σ.setTree i (Tree.forget (κ PUnit.unit))).setLock ℓ LockSt.held) =
            wslots σ := by
          unfold wslots
          rw [St.threads_setLock, St.lk_setLock, St.threads_setTree, St.lk_setTree,
            FMap.dom_insert, Finset.insert_eq_of_mem hℓd]
        rw [e1, WData.part_setLp, WData.part_setThr,
          Function.update_comm (show WSlot.thr i ≠ WSlot.lock ℓ by simp)]
        exact BigJoin.keep2 (thr_mem_wslots.2 hi) (lock_mem_wslots.2 hℓd) (by simp) he
          (join_comm (join_emp e)) hp2'
      mem := h.mem
      ext := h.ext
      tree := fun j tr hj => by
        rw [St.tree_setLock] at hj
        exact h.proof_tree_setTree hi hsafe.supports j tr hj
      safe := fun j hj => by
        rw [St.threads_setLock, St.threads_setTree] at hj
        rw [Views.view_dropLock]
        exact h.proof_safe_thr hQm hSpm hD hsafe (Views.view_setView_self _ _ _) j
          (fun e => Views.view_setView_of_ne _ e _) hj
      hdls := fun b => by
        rw [St.mode_setLock, St.mode_setTree]
        exact h.hdls b
      cells := fun ℓ' => by
        rw [St.lk_setLock, St.lk_setTree]
        show (z.2.2.1.insert ℓ (LCell.full true (d.lf ℓ))).val ℓ' =
          ((σ.lk.insert ℓ LockSt.held).val ℓ').map fun s => LCell.full s.heldB (d.lf ℓ')
        by_cases e : ℓ' = ℓ
        · subst e
          rw [FMap.val_insert_self, FMap.val_insert_self]
          rfl
        · rw [FMap.val_insert_of_ne _ e, FMap.val_insert_of_ne _ e]
          exact h.cells ℓ'
      free := fun ℓ' hl => by
        rw [St.lk_setLock, St.lk_setTree] at hl
        show Function.update d.lp ℓ emp ℓ' ∈ semR (d.lf ℓ') _
        by_cases e : ℓ' = ℓ
        · subst e
          rw [FMap.val_insert_self] at hl
          cases hl
        · rw [FMap.val_insert_of_ne _ e] at hl
          rw [Function.update_of_ne e, Views.lock_dropLock_of_ne _ e, Views.lock_setView]
          exact h.free ℓ' hl
      held := fun ℓ' hl => by
        rw [St.lk_setLock, St.lk_setTree] at hl
        show Function.update d.lp ℓ emp ℓ' = emp
        by_cases e : ℓ' = ℓ
        · subst e
          rw [Function.update_self]
        · rw [FMap.val_insert_of_ne _ e] at hl
          rw [Function.update_of_ne e]
          exact h.held ℓ' hl
      thrD := by
        rw [St.thr_setLock, St.thr_dom_setTree]
        exact h.thrD.trans hD
      zD := by
        rw [proof_supp_cell_flip hW1 hab2 hfl rfl]
        exact h.zD.trans hD
      vD := ((Views.proof_supp_dropLock_subset _ _).trans (Views.proof_supp_setView_subset 𝒱 i _)).trans
        (Finset.union_subset (Finset.union_subset (h.vD.trans hD) hsafe.supp_view)
          ((h.proof_supp_thr hi).trans hD)) }

theorem Good.proof_step_release (hW1 : NomSepAlg.W1 𝔸 Mem) (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸} {ℓ : 𝔸}
    {κ' : (thrSig 𝔸 S).R ⟨.inr .release, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .release, ℓ⟩ κ'))
    (hheld : σ.lk.val ℓ = some LockSt.held) :
    ∃ D' d' z', D ⊆ D' ∧ Good MB semR W Qm Spm g D'
      ((σ.setTree i (κ' PUnit.unit)).setLock ℓ LockSt.free) (𝒱.setLock ℓ (𝒱.view i)) m d' z' := by
  obtain ⟨hi, v₁, κ, hc, hv, rfl⟩ := h.proof_node ht
  have hv' : ℓ = v₁ := hv.symm
  subst hv'
  have hs := h.safe i hi
  rw [hc] at hs
  obtain ⟨cl, p₀, pR, p₁, hcl, -, hjp, hpR, hjR, hgo⟩ :=
    (hs.unfold.old proof_xOld_of_thr).release ℓ κ rfl
  have hℓd : ℓ ∈ σ.lk.dom := FMap.mem_dom_of_eq_some hheld
  obtain ⟨e, E, he, hje, -, hjE⟩ := BigJoin.take2 (thr_mem_wslots.2 hi) (lock_mem_wslots.2 hℓd)
    (by simp) h.prod
  have hje' : Join (d.lp ℓ) e E := hje
  rw [h.held ℓ hheld] at hje'
  obtain rfl : e = E := join_func (join_comm (join_emp e)) hje'
  have hz : z.2.2.1.val ℓ = some (LCell.full true (d.lf ℓ)) := h.proof_cell_of hheld
  obtain ⟨hfml, -⟩ := cell_sub_full (Sub.trans ⟨p₀, hjp⟩ ⟨e, join_comm hjE⟩) hz
  rw [hfml] at hpR
  obtain ⟨ab, hab1, hab2⟩ := join_xchg hjp hjE
  have hfl := cell_flip hab2 hz (Or.inl hcl) false
  obtain ⟨q, hq1, hq2⟩ := join_xchg hab1 hfl
  obtain ⟨p', hp1, hp2⟩ := join_assoc hjR hq1
  obtain ⟨E', hE1, hE2⟩ := join_assoc (join_comm hp2) hq2
  have hsafe := hgo p' hp1
  refine ⟨D, (d.setThr i (κ PUnit.unit) p').setLp ℓ pR,
    (z.1, z.2.1, z.2.2.1.insert ℓ (LCell.full false (d.lf ℓ)), z.2.2.2), subset_rfl, ?_⟩
  exact
    { prod := by
        have e1 : wslots ((σ.setTree i (Tree.forget (κ PUnit.unit))).setLock ℓ LockSt.free) =
            wslots σ := by
          unfold wslots
          rw [St.threads_setLock, St.lk_setLock, St.threads_setTree, St.lk_setTree,
            FMap.dom_insert, Finset.insert_eq_of_mem hℓd]
        rw [e1, WData.part_setLp, WData.part_setThr,
          Function.update_comm (show WSlot.thr i ≠ WSlot.lock ℓ by simp)]
        exact BigJoin.keep2 (thr_mem_wslots.2 hi) (lock_mem_wslots.2 hℓd) (by simp) he hE1 hE2
      mem := h.mem
      ext := h.ext
      tree := fun j tr hj => by
        rw [St.tree_setLock] at hj
        exact h.proof_tree_setTree hi hsafe.supports j tr hj
      safe := fun j hj => by
        rw [St.threads_setLock, St.threads_setTree] at hj
        exact h.proof_safe_thr hQm hSpm subset_rfl hsafe (Views.view_setLock _ _ _ _) j
          (fun _ => Views.view_setLock _ _ _ _) hj
      hdls := fun b => by
        rw [St.mode_setLock, St.mode_setTree]
        exact h.hdls b
      cells := fun ℓ' => by
        rw [St.lk_setLock, St.lk_setTree]
        show (z.2.2.1.insert ℓ (LCell.full false (d.lf ℓ))).val ℓ' =
          ((σ.lk.insert ℓ LockSt.free).val ℓ').map fun s => LCell.full s.heldB (d.lf ℓ')
        by_cases e : ℓ' = ℓ
        · subst e
          rw [FMap.val_insert_self, FMap.val_insert_self]
          rfl
        · rw [FMap.val_insert_of_ne _ e, FMap.val_insert_of_ne _ e]
          exact h.cells ℓ'
      free := fun ℓ' hl => by
        rw [St.lk_setLock, St.lk_setTree] at hl
        show Function.update d.lp ℓ pR ℓ' ∈ semR (d.lf ℓ') _
        by_cases e : ℓ' = ℓ
        · subst e
          rw [Function.update_self, Views.lock_setLock_self]
          exact hpR
        · rw [FMap.val_insert_of_ne _ e] at hl
          rw [Function.update_of_ne e, Views.lock_setLock_of_ne _ e]
          exact h.free ℓ' hl
      held := fun ℓ' hl => by
        rw [St.lk_setLock, St.lk_setTree] at hl
        show Function.update d.lp ℓ pR ℓ' = emp
        by_cases e : ℓ' = ℓ
        · subst e
          rw [FMap.val_insert_self] at hl
          cases hl
        · rw [FMap.val_insert_of_ne _ e] at hl
          rw [Function.update_of_ne e]
          exact h.held ℓ' hl
      thrD := by
        rw [St.thr_setLock, St.thr_dom_setTree]
        exact h.thrD
      zD := by
        rw [proof_supp_cell_flip hW1 hab2 hfl rfl]
        exact h.zD
      vD := (Views.proof_supp_setLock_subset 𝒱 ℓ _).trans (Finset.insert_subset
        (h.proof_lkD hℓd) (Finset.union_subset h.vD ((Views.supp_view_subset 𝒱 i).trans h.vD))) }

theorem Good.proof_step_destroy (hW1 : NomSepAlg.W1 𝔸 Mem) (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸} {ℓ : 𝔸}
    {κ' : (thrSig 𝔸 S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ'))
    (hfree : σ.lk.val ℓ = some LockSt.free) :
    ∃ D' d' z', D ⊆ D' ∧ Good MB semR W Qm Spm g D'
      ((σ.setTree i (κ' PUnit.unit)).dropLock ℓ)
      ((𝒱.setView i (𝒱.view i ⊔ 𝒱.lock ℓ)).dropLock ℓ) m d' z' := by
  obtain ⟨hi, v₁, κ, hc, hv, rfl⟩ := h.proof_node ht
  have hv' : ℓ = v₁ := hv.symm
  subst hv'
  have hs := h.safe i hi
  rw [hc] at hs
  obtain ⟨Rf, p₀, hjp, hgo⟩ := (hs.unfold.old proof_xOld_of_thr).destroy ℓ κ rfl
  have hℓd : ℓ ∈ σ.lk.dom := FMap.mem_dom_of_eq_some hfree
  obtain ⟨e, E, he, hje, -, hjE⟩ := BigJoin.take2 (thr_mem_wslots.2 hi) (lock_mem_wslots.2 hℓd)
    (by simp) h.prod
  have hz : z.2.2.1.val ℓ = some (LCell.full false (d.lf ℓ)) := h.proof_cell_of hfree
  have hz' := cell_full_sub (Sub.trans ⟨p₀, hjp⟩ ⟨E, join_comm hjE⟩)
  have hfml : Rf = d.lf ℓ := congrArg LCell.fml (Option.some.inj (hz'.symm.trans hz))
  have hpR : d.lp ℓ ∈ semR Rf (𝒱.lock ℓ) := by
    rw [hfml]
    exact h.free ℓ hfree
  obtain ⟨w, hw1, hw2⟩ := join_assoc (join_comm hjp) hjE
  obtain rfl : w = _ := join_cancel (join_comm hw2) (join_cell_erase hz')
  obtain ⟨p', hp1, hp2⟩ := join_assoc' hw1 hje
  have hsafe := hgo _ _ hpR p' hp1
  have hD : D ⊆ D ∪ supp (d.lp ℓ) ∪ supp (𝒱.lock ℓ) :=
    Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨_, d.setThr i (κ PUnit.unit) p', (z.1, z.2.1, z.2.2.1.erase ℓ, z.2.2.2), hD, ?_⟩
  exact
    { prod := by
        have e1 : wslots ((σ.setTree i (Tree.forget (κ PUnit.unit))).dropLock ℓ) =
            (wslots σ).erase (WSlot.lock ℓ) := by
          unfold wslots
          rw [St.threads_dropLock, St.lk_dropLock, St.threads_setTree, St.lk_setTree,
            FMap.dom_erase]
          ext s
          cases s <;> simp
        rw [e1, WData.part_setThr]
        have := BigJoin.del2 (d.part g (.lock ℓ)) (thr_mem_wslots.2 hi) (by simp) he hp2
        rwa [Function.update_eq_self] at this
      mem := h.mem
      ext := h.ext
      tree := fun j tr hj => by
        rw [St.tree_dropLock] at hj
        exact h.proof_tree_setTree hi hsafe.supports j tr hj
      safe := fun j hj => by
        rw [St.threads_dropLock, St.threads_setTree] at hj
        rw [Views.view_dropLock]
        exact h.proof_safe_thr hQm hSpm hD hsafe (Views.view_setView_self _ _ _) j
          (fun e => Views.view_setView_of_ne _ e _) hj
      hdls := fun b => by
        rw [St.mode_dropLock, St.mode_setTree]
        exact h.hdls b
      cells := fun ℓ' => by
        rw [St.lk_dropLock, St.lk_setTree]
        show (z.2.2.1.erase ℓ).val ℓ' = _
        by_cases e : ℓ' = ℓ
        · subst e
          rw [FMap.val_erase_self, FMap.val_erase_self]
          rfl
        · rw [FMap.val_erase_of_ne _ e, FMap.val_erase_of_ne _ e]
          exact h.cells ℓ'
      free := fun ℓ' hl => by
        rw [St.lk_dropLock, St.lk_setTree] at hl
        by_cases e : ℓ' = ℓ
        · subst e
          rw [FMap.val_erase_self] at hl
          cases hl
        · rw [FMap.val_erase_of_ne _ e] at hl
          rw [Views.lock_dropLock_of_ne _ e, Views.lock_setView]
          exact h.free ℓ' hl
      held := fun ℓ' hl => by
        rw [St.lk_dropLock, St.lk_setTree] at hl
        by_cases e : ℓ' = ℓ
        · subst e
          rw [FMap.val_erase_self] at hl
          cases hl
        · rw [FMap.val_erase_of_ne _ e] at hl
          exact h.held ℓ' hl
      thrD := by
        rw [St.thr_dropLock, St.thr_dom_setTree]
        exact h.thrD.trans hD
      zD := by
        have := part_W1 hW1 _ _ _ (join_cell_erase (W := Mem) hz')
        exact (Finset.subset_union_left.trans (le_of_eq this.symm)).trans (h.zD.trans hD)
      vD := ((Views.proof_supp_dropLock_subset _ _).trans (Views.proof_supp_setView_subset 𝒱 i _)).trans
        (Finset.union_subset (Finset.union_subset (h.vD.trans hD) hsafe.supp_view)
          ((h.proof_supp_thr hi).trans hD)) }

theorem Good.proof_not_fault (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) :
    ¬ RPoolFault MR₀ (σ, 𝒱) m := by
  intro hf
  generalize hc : (σ, 𝒱) = c at hf
  cases hf with
  | base ht hstep =>
    cases hc
    exact h.proof_not_fault_base ht hstep
  | @join _ _ i a _ _ ht hnj =>
    cases hc
    obtain ⟨hi, v₁, κ, hc', hv, rfl⟩ := h.proof_node ht
    have hv' : a = v₁ := hv.symm
    subst hv'
    have hs := h.safe i hi
    rw [hc'] at hs
    obtain ⟨Qf, p₀, hjp, -⟩ := (hs.unfold.old proof_xOld_of_thr).join a κ rfl
    obtain ⟨G, -, hj⟩ := h.prod.take (thr_mem_wslots.2 hi)
    exact hnj (St.joinable_iff.2
      (h.proof_of_hdl (hdl_sub (Sub.trans ⟨p₀, hjp⟩ ⟨G, join_comm hj⟩))).1)
  | @detach _ _ i a _ _ ht hnj =>
    cases hc
    obtain ⟨hi, v₁, κ, hc', hv, rfl⟩ := h.proof_node ht
    have hv' : a = v₁ := hv.symm
    subst hv'
    have hs := h.safe i hi
    rw [hc'] at hs
    obtain ⟨Qf, p₀, hjp, -⟩ := (hs.unfold.old proof_xOld_of_thr).detach a κ rfl
    obtain ⟨G, -, hj⟩ := h.prod.take (thr_mem_wslots.2 hi)
    exact hnj (St.joinable_iff.2
      (h.proof_of_hdl (hdl_sub (Sub.trans ⟨p₀, hjp⟩ ⟨G, join_comm hj⟩))).1)
  | @acquire _ _ i ℓ _ _ ht hl =>
    cases hc
    obtain ⟨hi, v₁, κ, hc', hv, rfl⟩ := h.proof_node ht
    have hv' : ℓ = v₁ := hv.symm
    subst hv'
    have hs := h.safe i hi
    rw [hc'] at hs
    obtain ⟨cl, p₀, -, hjp, -⟩ := (hs.unfold.old proof_xOld_of_thr).acquire ℓ κ rfl
    obtain ⟨G, -, hj⟩ := h.prod.take (thr_mem_wslots.2 hi)
    obtain ⟨cz, hcz, -⟩ := cell_sub (Sub.trans ⟨p₀, hjp⟩ ⟨G, join_comm hj⟩)
    have := h.cells ℓ
    rw [hcz, hl] at this
    cases this
  | @release _ _ i ℓ _ _ ht hl =>
    cases hc
    obtain ⟨hi, v₁, κ, hc', hv, rfl⟩ := h.proof_node ht
    have hv' : ℓ = v₁ := hv.symm
    subst hv'
    have hs := h.safe i hi
    rw [hc'] at hs
    obtain ⟨cl, p₀, pR, p₁, hcl, -, hjp, -⟩ := (hs.unfold.old proof_xOld_of_thr).release ℓ κ rfl
    obtain ⟨G, -, hj⟩ := h.prod.take (thr_mem_wslots.2 hi)
    have hsub : Sub (SSA.cell Mem ℓ cl) z := Sub.trans ⟨p₀, hjp⟩ ⟨G, join_comm hj⟩
    obtain ⟨cz, hcz, -⟩ := cell_sub hsub
    cases hs' : σ.lk.val ℓ with
    | none =>
      have := h.cells ℓ
      rw [hcz, hs'] at this
      cases this
    | some st =>
      have h2 := (cell_sub_full hsub (h.proof_cell_of hs')).2 hcl
      cases st with
      | free => cases h2
      | held => exact hl hs'
  | @destroy _ _ i ℓ _ _ ht hl =>
    cases hc
    obtain ⟨hi, v₁, κ, hc', hv, rfl⟩ := h.proof_node ht
    have hv' : ℓ = v₁ := hv.symm
    subst hv'
    have hs := h.safe i hi
    rw [hc'] at hs
    obtain ⟨Rf, p₀, hjp, -⟩ := (hs.unfold.old proof_xOld_of_thr).destroy ℓ κ rfl
    obtain ⟨G, -, hj⟩ := h.prod.take (thr_mem_wslots.2 hi)
    have hz' := cell_full_sub (Sub.trans ⟨p₀, hjp⟩ ⟨G, join_comm hj⟩)
    cases hs' : σ.lk.val ℓ with
    | none =>
      have := h.cells ℓ
      rw [hz', hs'] at this
      cases this
    | some st =>
      have h2 : false = st.heldB :=
        congrArg LCell.held (Option.some.inj (hz'.symm.trans (h.proof_cell_of hs')))
      cases st with
      | free => exact hl hs'
      | held => cases h2

theorem Good.proof_step (hW1 : NomSepAlg.W1 𝔸 Mem) (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) {c c' : St 𝔸 S X × Views 𝔸} {B : Finset 𝔸}
    (h : Good MB semR W Qm Spm g D c.1 c.2 m d z) (hstep : RPoolStep MR₀ c m B c' m')
    (hB : Disjoint B D) :
    ∃ D' d' z', D ⊆ D' ∧ Good MB semR W Qm Spm g D' c'.1 c'.2 m' d' z' := by
  cases hstep with
  | base ht hact _ _ => exact h.proof_step_base hQm hSpm ht hact hB
  | fork ht _ _ _ => exact h.proof_step_fork hW1 hQm hSpm ht (Finset.disjoint_singleton_left.1 hB)
  | join ht hr => exact h.proof_step_join hW1 hQm hSpm ht hr
  | detach ht hr => exact h.proof_step_detach hW1 hQm hSpm ht hr
  | newlock ht _ _ _ =>
    exact h.proof_step_newlock hW1 hQm hSpm ht (Finset.disjoint_singleton_left.1 hB)
  | acquire ht hl => exact h.proof_step_acquire hW1 hQm hSpm ht hl
  | release ht hl => exact h.proof_step_release hW1 hQm hSpm ht hl
  | destroy ht hl => exact h.proof_step_destroy hW1 hQm hSpm ht hl

theorem Good.proof_not_faultsIn (hE : MR₀.Equivariant) (hW1 : NomSepAlg.W1 𝔸 Mem)
    (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) :
    ∀ (n : ℕ) (D : Finset 𝔸) (c : St 𝔸 S X × Views 𝔸) (m : Mem₀) (d : WData 𝔸 S Mem Fml X)
      (z : Part 𝔸 Mem Fml), Good MB semR W Qm Spm g D c.1 c.2 m d z → ¬ RPoolFaultsIn MR₀ n c m
  | 0, _, _, _, _, _, h => h.proof_not_fault
  | n + 1, D, _, _, _, _, h => fun hf => by
    obtain ⟨B, c', m', hs, hd, hn⟩ := hf.avoid hE D
    obtain ⟨D', d', z', -, h'⟩ := h.proof_step hW1 hQm hSpm hs hd
    exact Good.proof_not_faultsIn hE hW1 hQm hSpm n D' c' m' d' z' h' hn

theorem Good.proof_done (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {x : X} (hx : σ.Done x) :
    (x, 𝒱.view Thr.main, d.pt Thr.main) ∈ Qm D ∧ Sub (d.pt Thr.main) z := by
  have ht : σ.tree Thr.main = some (Tree.ret x) := by rw [St.tree_main, hx.1]
  have hc := Tree.forget_eq_ret (h.tree _ _ ht).symm
  have hs := h.safe _ (St.main_mem_threads σ)
  rw [hc] at hs
  obtain ⟨G, -, hj⟩ := h.prod.take (thr_mem_wslots.2 (St.main_mem_threads σ))
  exact ⟨(rSafeX_ret_iff.1 hs).2.2, ⟨G, join_comm hj⟩⟩

theorem Good.proof_init (qf lf : 𝔸 → Fml) {c : Tree (thrSigF 𝔸 Fml S).R X} {p x Gx z : Part 𝔸 Mem Fml}
    {V : RA.View 𝔸} (hs : RSafeX MR semR E Qm Spm D V c p) (hx : W.Inv x z.1)
    (hxg : Join x g Gx) (hj : Join p Gx z) (hh : z.2.1 = FMap.empty) (hc : z.2.2.1 = FMap.empty)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) :
    Good MB semR W Qm Spm g D (St.init (Tree.forget c)) (Views.init V) (MB.mem z.1)
      ⟨fun _ => c, fun _ => p, qf, lf, fun _ => emp, x⟩ z where
  prod := by
    have e1 : wslots (St.init (S := S) (Tree.forget c)) =
        insert (WSlot.thr Thr.main) (insert WSlot.ext {WSlot.env}) := by
      unfold wslots
      rw [St.threads_init, St.lk_init, FMap.dom_empty]
      ext s
      simp only [Finset.mem_insert, Finset.mem_union, Finset.image_singleton, Finset.image_empty,
        Finset.mem_singleton, Finset.notMem_empty, or_false]
      tauto
    rw [e1]
    exact BigJoin.insert (by simp)
      (BigJoin.insert (by simp) (BigJoin.singleton _ WSlot.env) hxg) hj
  mem := rfl
  ext := hx
  tree i tr hi := by
    cases i with
    | inl a =>
      rw [St.tree_inl, St.thr_init, FMap.val_empty] at hi
      cases hi
    | inr u =>
      have := St.tree_init_main (𝔸 := 𝔸) (S := S) ⟨D, Tree.forget_supports hs.supports⟩
      exact (Option.some.inj (this.symm.trans hi)).symm
  safe i hi := by
    rw [St.threads_init, Finset.mem_singleton] at hi
    subst hi
    exact hs
  hdls a := by
    rw [hh, FMap.val_empty]
    show none = if (St.init (S := S) (Tree.forget c)).mode a = some ThrMode.joinable then _ else _
    rw [show (St.init (S := S) (Tree.forget c)).mode a = none from rfl, ite_eq_right (by simp)]
  cells ℓ := by
    rw [hc, St.lk_init, FMap.val_empty, FMap.val_empty]
    rfl
  free ℓ hl := by
    rw [St.lk_init, FMap.val_empty] at hl
    cases hl
  held ℓ _ := rfl
  thrD := by
    rw [St.thr_init, FMap.dom_empty]
    exact Finset.empty_subset D
  zD := hz
  vD := by
    show supp (𝔸 := 𝔸) (Views.mk V FMap.empty FMap.empty) ⊆ D
    rw [Views.supp_mk, FMap.supp_empty, Finset.union_empty, Finset.union_empty]
    exact hs.supp_view

end RAV

end SSA
