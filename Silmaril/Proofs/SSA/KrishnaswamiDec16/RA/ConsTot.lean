module

public import Silmaril.SSA.KrishnaswamiDec16.RA.ConsTot.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/ConsTot.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M Mem)
  {Fml : Type} [Nominal 𝔸 Fml] {X : Type} [Nominal 𝔸 X]

variable {tot : Prop} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}

theorem proof_rSafeDTot_of_safeDTot {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂) (hSp : ∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp O D₂)
    {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}
    {m : WithTop ℕ} {O : Finset ℕ} (hc : R.Cur V p.1) (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hs : M.SafeDTotRev tot sem lvl Q Sp D c (R.eraseP p) m O) :
    RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT Q) (R.upST Sp) D V c p m O := by
  refine Machine.SafeDTotRev.induction (P := fun Q Sp D c h m O =>
    (∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂) → (∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp O D₂) →
    ∀ (D' : Finset 𝔸) (V : RA.View 𝔸) (p : Part 𝔸 Mem Fml), D ⊆ D' → h = R.eraseP p →
      R.Cur V p.1 → supp (𝔸 := 𝔸) V ⊆ D' →
      RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT Q) (R.upST Sp) D' V c p m O) ?_ hs hQ hSp D V p
    subset_rfl rfl hc hV
  clear hs hV hc hSp hQ Q Sp D V c p m O
  rintro Q Sp D c _ m O hF hQ hSp D' V p hD rfl hc hV
  refine RSafeDTot.fold ?_
  have hsub : ∀ (q : Part 𝔸 Mem Fml) (Va : RA.View 𝔸),
      D ∪ supp (R.eraseP q) ⊆ D' ∪ supp q ∪ supp Va := fun q Va =>
    (Finset.union_subset_union hD (R.supp_eraseP q)).trans Finset.subset_union_left
  have hvw : ∀ (q : Part 𝔸 Mem Fml) (Va : RA.View 𝔸),
      supp (𝔸 := 𝔸) (V ⊔ Va) ⊆ D' ∪ supp q ∪ supp Va := fun q Va =>
    (RA.View.supp_sup_subset V Va).trans
      (Finset.union_subset_union (hV.trans Finset.subset_union_left) subset_rfl)
  exact
    { sup := supports_mono hD hF.sup
      view := hV
      bot := hF.bot
      ret := fun x e => ⟨hQ O D D' hD (hF.ret x e), hc⟩
      stop := fun κ e => ⟨hSp O D D' hD (hF.stop κ e), hc⟩
      base := fun k v κ e g w hj => by
        have h0 : M.step ⟨k, v⟩ (R.erase p.1) ≠ none :=
          (hF.base k v κ e emp (R.erase p.1) (join_emp _)).1
        obtain ⟨-, hne, hst⟩ := hF.base k v κ e (R.erase g) (R.erase w) (R.erase_join hj)
        refine ⟨R.act_safe k v hc hj h0, fun ht hO => hne ht ?_, fun B b V' w' hstep hd => ?_⟩
        · rw [R.step_erase k v V w hO]
          exact congrArg some (Set.image_empty _)
        obtain ⟨p', hj', hc', -, -⟩ := R.act_cur k v hc hj h0 B b V' w' hstep
        obtain ⟨h', hj'', -, hr⟩ := hst B b (R.erase w')
          (R.act_erase k v V w B b V' w' hstep).1 (hd.mono_right hD)
        obtain rfl : h' = R.erase p' := join_cancel hj'' (R.erase_join hj')
        have e1 : supp (𝔸 := 𝔸) (b, R.erase w') = supp b ∪ supp (R.erase w') := supp_prod _ _
        have e2 : supp (𝔸 := 𝔸) (((b, V'), w') : (S.Ret k × RA.View 𝔸) × Mem) =
            supp b ∪ supp V' ∪ supp w' := by rw [supp_prod, supp_prod]
        refine ⟨p', hj', hr hQ hSp _ V' (p', p.2) ?_ rfl hc' ?_⟩
        · rw [e1, e2]
          exact Finset.union_subset_union (Finset.union_subset_union hD (R.supp_erase w))
            (Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
              ((R.supp_erase w').trans Finset.subset_union_right))
        · rw [e2]
          exact (Finset.subset_union_right.trans Finset.subset_union_left).trans
            Finset.subset_union_right
      fork := fun P Qf κ e => by
        obtain ⟨hP, pc, pp, hpc, hj, hn, h⟩ := hF.fork P Qf κ e
        obtain ⟨rpc, rpp, hjr, rfl, rfl⟩ := R.eraseP_split hj
        obtain ⟨hcc, hcp⟩ := (R.cur_join hjr.1).1 hc
        refine ⟨(R.rPrecise_semUp sem).2 hP, rpc, rpp, ⟨hpc, hcc⟩, hjr, hn, fun a ha => ?_⟩
        have ha' : a ∉ D := fun h' => ha (hD h')
        have hi := Finset.insert_subset_insert a hD
        have hVi := hV.trans (Finset.subset_insert a D')
        refine ⟨?_, fun pp' hpp => ?_⟩
        · have := (h a ha').1.2 (fun _ _ _ _ => subset_rfl) (fun _ _ _ _ => subset_rfl) _ V rpc hi
            rfl hcc hVi
          rwa [R.upQT_empty, ← R.stopPostT_semUp] at this
        · have hj' := R.eraseP_join hpp
          rw [R.eraseP_hdl] at hj'
          exact ((h a ha').2 _ hj').2 hQ hSp _ V pp' hi rfl
            ((R.cur_join hpp.1).2 ⟨hcp, R.cur_emp V⟩) hVi
      join := fun a κ e => by
        obtain ⟨Qf, p₀, hj, hb, h⟩ := hF.join a κ e
        obtain ⟨rp₀, rh, hjr, rfl, eh⟩ := R.eraseP_split hj
        obtain rfl : rh = hdl Mem a Qf := R.eq_hdl_of_eraseP eh
        obtain ⟨hc₀, -⟩ := (R.cur_join hjr.1).1 hc
        refine ⟨Qf, rp₀, hjr, hb, fun Va pq hpq p' hp' => ?_⟩
        exact (h _ hpq.1 _ (R.eraseP_join hp')).2 hQ hSp _ _ p' (hsub pq Va) rfl
          ((R.cur_join hp'.1).2 ⟨R.cur_mono hc₀ (RA.View.le_sup_left V Va),
            R.cur_mono hpq.2 (RA.View.le_sup_right V Va)⟩) (hvw pq Va)
      detach := fun a κ e => by
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
        obtain ⟨rp₀, rh, hjr, rfl, eh⟩ := R.eraseP_split hj
        obtain rfl : rh = hdl Mem a Qf := R.eq_hdl_of_eraseP eh
        obtain ⟨hc₀, -⟩ := (R.cur_join hjr.1).1 hc
        exact ⟨Qf, rp₀, hjr, fun Va pq hpq => R.eq_emp_of_eraseP (he _ hpq.1),
          h.2 hQ hSp _ V rp₀ hD rfl hc₀ hV⟩
      newlock := fun Rf κ e => by
        obtain ⟨hP, pR, p₀, hm, hj, hn, h⟩ := hF.newlock Rf κ e
        obtain ⟨rpR, rp₀, hjr, rfl, rfl⟩ := R.eraseP_split hj
        obtain ⟨hcR, hc₀⟩ := (R.cur_join hjr.1).1 hc
        refine ⟨(R.rPrecise_semUp sem).2 hP, rpR, rp₀, ⟨hm, hcR⟩, hjr, hn, fun ℓ hl p' hp' => ?_⟩
        have hj' := R.eraseP_join hp'
        rw [R.eraseP_cell] at hj'
        exact (h ℓ (fun h' => hl (hD h')) _ hj').2 hQ hSp _ V p' (Finset.insert_subset_insert ℓ hD)
          rfl ((R.cur_join hp'.1).2 ⟨hc₀, R.cur_emp V⟩) (hV.trans (Finset.subset_insert ℓ D'))
      acquire := fun ℓ κ e => by
        obtain ⟨cl, p₀, hh, hj, hb, h⟩ := hF.acquire ℓ κ e
        obtain ⟨rp₀, rh, hjr, rfl, eh⟩ := R.eraseP_split hj
        obtain rfl : rh = cell Mem ℓ cl := R.eq_cell_of_eraseP eh
        obtain ⟨hc₀, -⟩ := (R.cur_join hjr.1).1 hc
        refine ⟨cl, rp₀, hh, hjr, hb, fun Vl pR hpR p₁ p' h1 h2 => ?_⟩
        have h1' := R.eraseP_join h1
        rw [R.eraseP_cell] at h1'
        have hc₁ : R.Cur V p₁.1 := (R.cur_join h1.1).2 ⟨hc₀, R.cur_emp V⟩
        exact (h _ hpR.1 _ _ h1' (R.eraseP_join h2)).2 hQ hSp _ _ p' (hsub pR Vl) rfl
          ((R.cur_join h2.1).2 ⟨R.cur_mono hc₁ (RA.View.le_sup_left V Vl),
            R.cur_mono hpR.2 (RA.View.le_sup_right V Vl)⟩) (hvw pR Vl)
      release := fun ℓ κ e => by
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', hn, h⟩ := hF.release ℓ κ e
        obtain ⟨rp₀, rh, hjr, rfl, eh⟩ := R.eraseP_split hj
        obtain rfl : rh = cell Mem ℓ cl := R.eq_cell_of_eraseP eh
        obtain ⟨rpR, rp₁, hjr', rfl, rfl⟩ := R.eraseP_split hj'
        obtain ⟨hc₀, -⟩ := (R.cur_join hjr.1).1 hc
        obtain ⟨hcR, hc₁⟩ := (R.cur_join hjr'.1).1 hc₀
        refine ⟨cl, rp₀, rpR, rp₁, hh, (R.rPrecise_semUp sem).2 hpr, hjr, ⟨hm, hcR⟩, hjr', hn,
          fun p' hp' => ?_⟩
        have hp'' := R.eraseP_join hp'
        rw [R.eraseP_cell] at hp''
        exact (h _ hp'').2 hQ hSp _ V p' hD rfl ((R.cur_join hp'.1).2 ⟨hc₁, R.cur_emp V⟩) hV
      destroy := fun ℓ κ e => by
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
        obtain ⟨rp₀, rh, hjr, rfl, eh⟩ := R.eraseP_split hj
        obtain rfl : rh = cell Mem ℓ (LCell.full false Rf) := R.eq_cell_of_eraseP eh
        obtain ⟨hc₀, -⟩ := (R.cur_join hjr.1).1 hc
        refine ⟨Rf, rp₀, hjr, fun Vl pR hpR p' hp' => ?_⟩
        exact (h _ hpR.1 _ (R.eraseP_join hp')).2 hQ hSp _ _ p' (hsub pR Vl) rfl
          ((R.cur_join hp'.1).2 ⟨R.cur_mono hc₀ (RA.View.le_sup_left V Vl),
            R.cur_mono hpR.2 (RA.View.le_sup_right V Vl)⟩) (hvw pR Vl) }

theorem proof_safeDTot_of_rSafeDTot {Q : PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 Mem Fml} {m : WithTop ℕ} {O : Finset ℕ} (hc : R.Cur V p.1)
    (hp : supp (𝔸 := 𝔸) p.1 ⊆ D)
    (hs : RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT Q) (R.upST Sp) D V c p m O) :
    M.SafeDTotRev tot sem lvl Q Sp D c (R.eraseP p) m O := by
  refine RSafeDTot.induction (P := fun Q' Sp' D V c p m O =>
    ∀ (Q : PostT 𝔸 W Fml X) (Sp : PostP 𝔸 W Fml), Q' = R.upQT Q → Sp' = R.upST Sp →
      R.CurIn V D p → M.SafeDTotRev tot sem lvl Q Sp D c (R.eraseP p) m O) ?_ hs Q Sp rfl rfl
    ⟨hc, hp⟩
  clear hs hp hc Q Sp D V c p m O
  rintro _ _ D V c p m O hF Q Sp rfl rfl ok
  refine Machine.SafeDTotRev.fold ?_
  have hV := hF.view
  exact
    { sup := hF.sup
      bot := hF.bot
      ret := fun x e => (hF.ret x e).1
      stop := fun κ e => (hF.stop κ e).1
      base := fun k v κ e g w hj => by
        obtain ⟨mm, hjm, rfl⟩ := R.join_of_erase (m₁ := p.1) (m₂ := R.lift g)
          (by rw [R.erase_lift]; exact hj)
        obtain ⟨hnf, hne, hst⟩ := hF.base k v κ e (R.lift g) mm hjm
        have h0 : M.step ⟨k, v⟩ (R.erase p.1) ≠ none := fun h =>
          (hF.base k v κ e emp p.1 (join_emp _)).1 (R.act_fault k v V p.1 h)
        refine ⟨fun h => hnf (R.act_fault k v V mm h), fun ht hO => ?_,
          fun B b w' hstep hd => ?_⟩
        · cases hM : R.MR.step (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) mm with
          | none => exact hnf hM
          | some O' =>
            have h1 := R.step_erase k v V mm hM
            rw [hO] at h1
            have hE : O' = ∅ := Set.image_eq_empty.1 (Option.some.inj h1).symm
            exact hne ht (hM.trans (congrArg some hE))
        have hsm : supp (𝔸 := 𝔸) mm = supp p.1 ∪ supp g := by rw [R.w1 _ _ _ hjm, R.supp_lift]
        have hsw : supp (𝔸 := 𝔸) (R.erase mm) = supp (R.erase p.1) ∪ supp g := R.sc_w1 _ _ _ hj
        have hv : supp (𝔸 := 𝔸) v ⊆ D :=
          supp_subset (Machine.supports_arg (S' := thrSigF 𝔸 Fml S) (k := Sum.inl k)
            (Tree.supports_node_act (e ▸ hF.sup)))
        have hBw : Disjoint B (supp (R.erase mm)) := hstep.choose_spec.2.2.2
        have hBm : Disjoint B (supp mm) := by
          rw [hsm, Finset.disjoint_union_right]
          exact ⟨hd.mono_right ok.2,
            hBw.mono_right (by rw [hsw]; exact Finset.subset_union_right)⟩
        obtain ⟨V', m', hstep', rfl⟩ := R.act_lift k v V mm hnf B b w' hstep (hd.mono_right hv)
          (hd.mono_right hV) hBm
        obtain ⟨p', hj', hr⟩ := hst B b V' m' hstep' hd
        obtain ⟨p'', hj'', hc', hV', hp'⟩ := R.act_cur k v ok.1 hjm h0 B b V' m' hstep'
        obtain rfl : p'' = p' := join_cancel hj'' hj'
        have hje : Join (R.erase p'') g (R.erase m') := by
          have := R.erase_join hj'
          rwa [R.erase_lift] at this
        have hVD : supp (𝔸 := 𝔸) V' ⊆ D ∪ supp b :=
          hV'.trans (Finset.union_subset_union_left (Finset.union_subset hv hV))
        have hpD : supp (𝔸 := 𝔸) p'' ⊆ D ∪ supp b :=
          hp'.trans (Finset.union_subset_union_left
            (Finset.union_subset (Finset.union_subset hv hV) ok.2))
        have e1 : supp (𝔸 := 𝔸) (b, R.erase m') = supp b ∪ supp (R.erase m') := supp_prod _ _
        have e2 : supp (𝔸 := 𝔸) (((b, V'), m') : (S.Ret k × RA.View 𝔸) × Mem) =
            supp b ∪ supp V' ∪ supp m' := by rw [supp_prod, supp_prod]
        have hsm' : supp (𝔸 := 𝔸) m' = supp p'' ∪ supp g := by
          rw [R.w1 _ _ _ hj', R.supp_lift]
        have hsw' : supp (𝔸 := 𝔸) (R.erase m') = supp (R.erase p'') ∪ supp g := R.sc_w1 _ _ _ hje
        have eD : D ∪ supp mm ∪ supp (((b, V'), m') : (S.Ret k × RA.View 𝔸) × Mem) =
            D ∪ supp (R.erase mm) ∪ supp (b, R.erase m') := by
          rw [e1, e2, hsm, hsm', hsw, hsw']
          ext a
          have f1 := @ok.2 a
          have f2 := @hVD a
          have f3 := @hpD a
          have f4 := @R.supp_erase p.1 a
          have f5 := @R.supp_erase p'' a
          simp only [Finset.mem_union] at f2 f3 ⊢
          constructor
          · rintro ((h | h | h) | (h | h) | h | h)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inl (f1 h))
            · exact Or.inl (Or.inr (Or.inr h))
            · exact Or.inr (Or.inl h)
            · exact (f2 h).elim (fun h => Or.inl (Or.inl h)) fun h => Or.inr (Or.inl h)
            · exact (f3 h).elim (fun h => Or.inl (Or.inl h)) fun h => Or.inr (Or.inl h)
            · exact Or.inl (Or.inr (Or.inr h))
          · rintro ((h | h | h) | h | h | h)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr (Or.inl (f4 h)))
            · exact Or.inl (Or.inr (Or.inr h))
            · exact Or.inr (Or.inl (Or.inl h))
            · exact Or.inr (Or.inr (Or.inl (f5 h)))
            · exact Or.inl (Or.inr (Or.inr h))
        rw [eD] at hr
        refine ⟨R.erase p'', hje, hr.2 Q Sp rfl rfl ⟨hc', hpD.trans ?_⟩⟩
        rw [e1]
        exact Finset.union_subset_union Finset.subset_union_left Finset.subset_union_left
      fork := fun P Qf κ e => by
        obtain ⟨hP, pc, pp, hpc, hj, hn, h⟩ := hF.fork P Qf κ e
        obtain ⟨okc, okp⟩ := ok.split hj
        refine ⟨(R.rPrecise_semUp sem).1 hP, R.eraseP pc, R.eraseP pp, hpc.1, R.eraseP_join hj,
          hn, fun a ha => ⟨?_, fun pp' hpp => ?_⟩⟩
        · exact (h a ha).1.2 _ _ R.upQT_empty.symm (R.stopPostT_semUp tot sem Qf)
            (okc.mono le_rfl (Finset.subset_insert a D))
        · obtain ⟨rpp', hjr, rfl⟩ := R.join_of_eraseP (p := pp) (q := hdl Mem a Qf)
            (by rw [R.eraseP_hdl]; exact hpp)
          exact ((h a ha).2 rpp' hjr).2 Q Sp rfl rfl
            ((okp.join (R.curIn_tok V D rfl) hjr).mono le_rfl (Finset.subset_insert a D))
      join := fun a κ e => by
        obtain ⟨Qf, p₀, hj, hb, h⟩ := hF.join a κ e
        have ok₀ := (ok.split hj).1
        refine ⟨Qf, R.eraseP p₀, by have := R.eraseP_join hj; rwa [R.eraseP_hdl] at this, hb,
          fun pq hpq p' hp' => ?_⟩
        obtain ⟨rp', hjr, rfl⟩ := R.join_of_eraseP (p := p₀) (q := R.liftP pq)
          (by rw [R.eraseP_liftP]; exact hp')
        have hr := h (R.vlift pq.1) (R.liftP pq) (R.liftP_mem sem hpq) rp' hjr
        rw [R.union_supp_liftP] at hr
        exact hr.2 Q Sp rfl rfl
          ((ok₀.mono (RA.View.le_sup_left _ _) Finset.subset_union_left).join
            ((R.curIn_liftP pq).mono (RA.View.le_sup_right _ _) Finset.subset_union_right) hjr)
      detach := fun a κ e => by
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
        refine ⟨Qf, R.eraseP p₀, by have := R.eraseP_join hj; rwa [R.eraseP_hdl] at this,
          fun pq hpq => ?_, h.2 Q Sp rfl rfl (ok.split hj).1⟩
        calc pq = R.eraseP (R.liftP pq) := (R.eraseP_liftP pq).symm
          _ = R.eraseP emp := by rw [he (R.vlift pq.1) (R.liftP pq) (R.liftP_mem sem hpq)]
          _ = emp := R.eraseP_emp
      newlock := fun Rf κ e => by
        obtain ⟨hP, pR, p₀, hm, hj, hn, h⟩ := hF.newlock Rf κ e
        have ok₀ := (ok.split hj).2
        refine ⟨(R.rPrecise_semUp sem).1 hP, R.eraseP pR, R.eraseP p₀, hm.1, R.eraseP_join hj,
          hn, fun ℓ hl p' hp' => ?_⟩
        obtain ⟨rp', hjr, rfl⟩ := R.join_of_eraseP (p := p₀)
          (q := cell Mem ℓ (LCell.full false Rf)) (by rw [R.eraseP_cell]; exact hp')
        exact (h ℓ hl rp' hjr).2 Q Sp rfl rfl
          ((ok₀.join (R.curIn_tok V D rfl) hjr).mono le_rfl (Finset.subset_insert ℓ D))
      acquire := fun ℓ κ e => by
        obtain ⟨cl, p₀, hh, hj, hb, h⟩ := hF.acquire ℓ κ e
        have ok₀ := (ok.split hj).1
        refine ⟨cl, R.eraseP p₀, hh, by have := R.eraseP_join hj; rwa [R.eraseP_cell] at this,
          hb, fun pR hpR p₁ p' h1 h2 => ?_⟩
        obtain ⟨rp₁, hjr₁, rfl⟩ := R.join_of_eraseP (p := p₀)
          (q := cell Mem ℓ (cl.setHeld true)) (by rw [R.eraseP_cell]; exact h1)
        obtain ⟨rp', hjr, rfl⟩ := R.join_of_eraseP (p := rp₁) (q := R.liftP pR)
          (by rw [R.eraseP_liftP]; exact h2)
        have hr := h (R.vlift pR.1) (R.liftP pR) (R.liftP_mem sem hpR) rp₁ rp' hjr₁ hjr
        rw [R.union_supp_liftP] at hr
        have ok₁ := ok₀.join (R.curIn_tok V D rfl) hjr₁
        exact hr.2 Q Sp rfl rfl
          ((ok₁.mono (RA.View.le_sup_left _ _) Finset.subset_union_left).join
            ((R.curIn_liftP pR).mono (RA.View.le_sup_right _ _) Finset.subset_union_right) hjr)
      release := fun ℓ κ e => by
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', hn, h⟩ := hF.release ℓ κ e
        have ok₁ := ((ok.split hj).1.split hj').2
        refine ⟨cl, R.eraseP p₀, R.eraseP pR, R.eraseP p₁, hh, (R.rPrecise_semUp sem).1 hpr,
          by have := R.eraseP_join hj; rwa [R.eraseP_cell] at this, hm.1, R.eraseP_join hj', hn,
          fun p' hp' => ?_⟩
        obtain ⟨rp', hjr, rfl⟩ := R.join_of_eraseP (p := p₁)
          (q := cell Mem ℓ (cl.setHeld false)) (by rw [R.eraseP_cell]; exact hp')
        exact (h rp' hjr).2 Q Sp rfl rfl (ok₁.join (R.curIn_tok V D rfl) hjr)
      destroy := fun ℓ κ e => by
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
        have ok₀ := (ok.split hj).1
        refine ⟨Rf, R.eraseP p₀, by have := R.eraseP_join hj; rwa [R.eraseP_cell] at this,
          fun pR hpR p' hp' => ?_⟩
        obtain ⟨rp', hjr, rfl⟩ := R.join_of_eraseP (p := p₀) (q := R.liftP pR)
          (by rw [R.eraseP_liftP]; exact hp')
        have hr := h (R.vlift pR.1) (R.liftP pR) (R.liftP_mem sem hpR) rp' hjr
        rw [R.union_supp_liftP] at hr
        exact hr.2 Q Sp rfl rfl
          ((ok₀.mono (RA.View.le_sup_left _ _) Finset.subset_union_left).join
            ((R.curIn_liftP pR).mono (RA.View.le_sup_right _ _) Finset.subset_union_right) hjr) }

end Over

end RAV

end SSA
