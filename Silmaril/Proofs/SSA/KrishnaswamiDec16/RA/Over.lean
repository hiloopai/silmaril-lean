module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Over.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Over.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M Mem)

theorem proof_step_erase (k : S.Kind) (a : S.Arg k) (V : RA.View 𝔸) (m : Mem)
    {O' : Set (Res 𝔸 ((S.Ret k × RA.View 𝔸) × Mem))}
    (hstep : R.MR.step (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m = some O') :
    M.step ⟨k, a⟩ (R.erase m) = some (R.eraseOut k '' O') := by
  have h0 : R.MR.step (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m ≠ none := by
    rw [hstep]
    exact Option.some_ne_none O'
  cases hM : M.step ⟨k, a⟩ (R.erase m) with
  | none => exact (h0 (R.act_fault k a V m hM)).elim
  | some O =>
    refine congrArg some (Set.ext fun o => ⟨fun ho => ?_, ?_⟩)
    · obtain ⟨B, ⟨b, h'⟩, rfl, hd⟩ := Res.exists_rep_disjoint o (supp a ∪ supp V ∪ supp m)
      rw [Finset.disjoint_union_right, Finset.disjoint_union_right] at hd
      have hsub : Disjoint (B ∩ supp (𝔸 := 𝔸) (b, h')) (supp (𝔸 := 𝔸) (R.erase m)) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right (R.supp_erase m) hd.2)
      obtain ⟨V', m', ⟨O₂, hstep₂, hmem, -, -⟩, rfl⟩ := R.act_lift k a V m h0
        (B ∩ supp (𝔸 := 𝔸) (b, h')) b h'
        ⟨O, hM, by rw [Res.mk_inter_supp]; exact ho, Finset.inter_subset_right, hsub⟩
        (Finset.disjoint_of_subset_left Finset.inter_subset_left hd.1.1)
        (Finset.disjoint_of_subset_left Finset.inter_subset_left hd.1.2)
        (Finset.disjoint_of_subset_left Finset.inter_subset_left hd.2)
      obtain rfl : O₂ = O' := Option.some.inj (hstep₂.symm.trans hstep)
      exact ⟨_, hmem, (R.eraseOut_mk k _ b V' m').trans (Res.mk_inter_supp B _)⟩
    · rintro ⟨o', ho', rfl⟩
      obtain ⟨B, ⟨⟨b, V'⟩, m'⟩, rfl, hd⟩ := Res.exists_rep_disjoint o' (supp m)
      have e := Res.mk_inter_supp (𝔸 := 𝔸) B (((b, V'), m') : (S.Ret k × RA.View 𝔸) × Mem)
      obtain ⟨⟨O₂, hstep₂, hmem, -, -⟩, -⟩ := R.act_erase k a V m
        (B ∩ supp (𝔸 := 𝔸) (((b, V'), m') : (S.Ret k × RA.View 𝔸) × Mem)) b V' m'
        ⟨O', hstep, (congrArg (fun o => o ∈ O') e).mpr ho', Finset.inter_subset_right,
          Finset.disjoint_of_subset_left Finset.inter_subset_left hd⟩
      obtain rfl : O₂ = O := Option.some.inj (hstep₂.symm.trans hM)
      exact (congrArg (fun o => R.eraseOut k o ∈ O₂) e).mp hmem

theorem proof_step_fault_or (k : S.Kind) (a : S.Arg k) (V : RA.View 𝔸) (m : Mem) :
    R.MR.step (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m = none ∨
      (R.MR.step (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m).map (fun O' => R.eraseOut k '' O') =
        M.step ⟨k, a⟩ (R.erase m) := by
  cases h : R.MR.step (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m with
  | none => exact Or.inl rfl
  | some O' => exact Or.inr (R.proof_step_erase k a V m h).symm

include R in
theorem proof_sc_w1 : NomSepAlg.W1 𝔸 W := by
  intro h g w hj
  apply Finset.Subset.antisymm
  · obtain ⟨m, hjm, rfl⟩ := R.join_of_erase (m₁ := R.lift h) (m₂ := R.lift g)
      (by rw [R.erase_lift, R.erase_lift]; exact hj)
    refine (R.supp_erase m).trans ?_
    rw [R.w1 _ _ _ hjm, R.supp_lift, R.supp_lift]
  · obtain ⟨m₁, m₂, hjm, rfl, rfl⟩ := R.erase_split (m := R.lift w)
      (by rw [R.erase_lift]; exact hj)
    rw [← R.supp_lift w, R.w1 _ _ _ hjm]
    exact Finset.union_subset_union (R.supp_erase m₁) (R.supp_erase m₂)

theorem proof_eraseOut_smul (k : S.Kind) (π : FinPerm 𝔸)
    (o : Res 𝔸 ((S.Ret k × RA.View 𝔸) × Mem)) : R.eraseOut k (π • o) = π • R.eraseOut k o :=
  Res.map_smul _ _ π o

theorem proof_step_erase_cur (k : S.Kind) (a : S.Arg k) {V : RA.View 𝔸} {m : Mem} (hc : R.Cur V m) :
    M.step ⟨k, a⟩ (R.erase m) =
      (R.MR.step (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m).map fun O' => R.eraseOut k '' O' := by
  rcases R.proof_step_fault_or k a V m with hn | he
  · by_cases h0 : M.step ⟨k, a⟩ (R.erase m) = none
    · rw [h0, hn]
      rfl
    · exact (R.act_safe k a hc (join_emp m) h0 hn).elim
  · exact he.symm

theorem proof_sc_step (k : S.Kind) (a : S.Arg k) (h : W) :
    M.step ⟨k, a⟩ h =
      (R.MR.step (⟨k, (a, R.vlift h)⟩ : (S.withView 𝔸).Act) (R.lift h)).map
        fun O' => R.eraseOut k '' O' := by
  have e := R.proof_step_erase_cur k a (R.cur_lift h)
  rwa [R.erase_lift] at e

include R in
theorem proof_sc_equivariant : M.Equivariant := by
  rintro π ⟨k, a⟩ h
  have e1 := R.proof_step_erase_cur k (π • a) (R.cur_smul (R.cur_lift h) π)
  rw [R.erase_smul, R.erase_lift] at e1
  have e2 := R.equivariant π (⟨k, (a, R.vlift h)⟩ : (S.withView 𝔸).Act) (R.lift h)
  show M.step ⟨k, π • a⟩ (π • h) = _
  rw [e1, R.proof_sc_step k a h]
  show (R.MR.step (π • (⟨k, (a, R.vlift h)⟩ : (S.withView 𝔸).Act)) (π • R.lift h)).map _ = _
  rw [e2]
  cases R.MR.step (⟨k, (a, R.vlift h)⟩ : (S.withView 𝔸).Act) (R.lift h) with
  | none => rfl
  | some O' =>
    refine congrArg some ?_
    show R.eraseOut k '' ((π • ·) '' O') = (π • ·) '' (R.eraseOut k '' O')
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨o', ho', rfl⟩, rfl⟩
      exact ⟨_, ⟨o', ho', rfl⟩, (R.proof_eraseOut_smul k π o').symm⟩
    · rintro _ ⟨_, ⟨o', ho', rfl⟩, rfl⟩
      exact ⟨_, ⟨o', ho', rfl⟩, R.proof_eraseOut_smul k π o'⟩

include R in
theorem proof_sc_noInvent : M.NoInvent := by
  rintro ⟨k, a⟩ h O hO o ho
  obtain ⟨O', hO', rfl⟩ := Option.map_eq_some_iff.1 ((R.proof_sc_step k a h).symm.trans hO)
  obtain ⟨o', ho', rfl⟩ := ho
  have h1 := R.noInvent (⟨k, (a, R.vlift h)⟩ : (S.withView 𝔸).Act) (R.lift h) O' hO' o' ho'
  rw [supp_actV, R.supp_lift] at h1
  rw [ActSig.supp_act]
  refine (supp_map_subset _ (fun π x => R.proof_eraseOut_smul k π x) o').trans (h1.trans ?_)
  exact Finset.union_subset
    (Finset.union_subset Finset.subset_union_left
      ((R.supp_vlift h).trans Finset.subset_union_right))
    Finset.subset_union_right

theorem proof_sc_step_split {k : S.Kind} {a : S.Arg k} {h g w : W}
    (h0 : M.step ⟨k, a⟩ h ≠ none) (hj : Join h g w) :
    ∃ m₁ m₂, Join m₁ m₂ (R.lift w) ∧ R.erase m₁ = h ∧ R.erase m₂ = g ∧
      R.Cur (R.vlift w) m₁ ∧
      R.MR.step (⟨k, (a, R.vlift w)⟩ : (S.withView 𝔸).Act) (R.lift w) ≠ none := by
  obtain ⟨m₁, m₂, hjm, rfl, rfl⟩ := R.erase_split (m := R.lift w) (by rw [R.erase_lift]; exact hj)
  have hc : R.Cur (R.vlift w) m₁ := ((R.cur_join hjm).1 (R.cur_lift w)).1
  exact ⟨m₁, m₂, hjm, rfl, rfl, hc, R.act_safe k a hc hjm h0⟩

include R in
theorem proof_sc_localAct (a : S.Act) : M.LocalAct a := by
  obtain ⟨k, a⟩ := a
  refine { safe := ?_, frame := ?_, move := ?_ }
  · intro h g w h0 hj
    obtain ⟨m₁, m₂, hjm, -, -, -, hne⟩ := R.proof_sc_step_split h0 hj
    intro hn
    exact hne (R.act_fault k a _ _ (by rw [R.erase_lift]; exact hn))
  · intro h g w O B b w' h0 hj hstep hmem hsub hda hdw
    obtain ⟨m₁, m₂, hjm, rfl, rfl, hc, hne⟩ := R.proof_sc_step_split h0 hj
    rw [ActSig.supp_act] at hda
    obtain ⟨V', m', hs, rfl⟩ := R.act_lift k a (R.vlift w) (R.lift w) hne B b w'
      ⟨O, by rw [R.erase_lift]; exact hstep, hmem, hsub, by rw [R.erase_lift]; exact hdw⟩
      hda (hdw.mono_right (R.supp_vlift w)) (by rw [R.supp_lift]; exact hdw)
    obtain ⟨p', hjp, -⟩ := R.act_cur k a hc hjm h0 B b V' m' hs
    exact ⟨R.erase p', R.erase_join hjp⟩
  · intro h g w O B b w' h' g₂ w₂ h0 hj hstep hmem hsub hda hdw hj' hj₂ hd
    obtain ⟨m₁, m₂, hjm, rfl, rfl, hc, hne⟩ := R.proof_sc_step_split h0 hj
    rw [ActSig.supp_act] at hda
    obtain ⟨V', m', hs, rfl⟩ := R.act_lift k a (R.vlift w) (R.lift w) hne B b w'
      ⟨O, by rw [R.erase_lift]; exact hstep, hmem, hsub, by rw [R.erase_lift]; exact hdw⟩
      hda (hdw.mono_right (R.supp_vlift w)) (by rw [R.supp_lift]; exact hdw)
    obtain ⟨p', hjp, -⟩ := R.act_cur k a hc hjm h0 B b V' m' hs
    obtain rfl : R.erase p' = h' := join_cancel (R.erase_join hjp) hj'
    obtain ⟨n, hjn, rfl⟩ := R.join_of_erase (m₁ := m₁) (m₂ := R.lift g₂)
      (by rw [R.erase_lift]; exact hj₂)
    obtain ⟨O', hO', hmem', hsub', hdm⟩ := hs
    have hB : Disjoint B (supp (𝔸 := 𝔸) (⟨k, (a, R.vlift w)⟩ : (S.withView 𝔸).Act)) := by
      rw [supp_actV, Finset.disjoint_union_right]
      exact ⟨hda, hdw.mono_right (R.supp_vlift w)⟩
    obtain ⟨n', O₂, hjn', hO₂, hmem₂⟩ := (R.localAct _).move
      (R.act_safe k a hc (join_emp m₁) h0) hjm hO' hmem' hsub' hB hdm hjp hjn
      (by rw [R.supp_lift]; exact hd)
    refine ⟨R.erase n', R.eraseOut k '' O₂, ?_, R.proof_step_erase k a _ n hO₂, ?_⟩
    · have := R.erase_join hjn'
      rwa [R.erase_lift] at this
    · exact ⟨_, hmem₂, rfl⟩

end Over

end RAV

end SSA
