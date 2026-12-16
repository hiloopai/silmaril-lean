module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Cons.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Cons.lean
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
  {Fml : Type} [Nominal 𝔸 Fml]

theorem proof_supp_eraseP (p : Part 𝔸 Mem Fml) : supp (𝔸 := 𝔸) (R.eraseP p) ⊆ supp p := by
  have e : supp (𝔸 := 𝔸) p = supp p.1 ∪ supp p.2 := supp_prod p.1 p.2
  have e' : supp (𝔸 := 𝔸) (R.eraseP p) = supp (R.erase p.1) ∪ supp p.2 := supp_prod _ _
  rw [e, e']
  exact Finset.union_subset_union_left (R.supp_erase p.1)

theorem proof_supp_liftP (q : Part 𝔸 W Fml) : supp (𝔸 := 𝔸) (R.liftP q) = supp q := by
  have e : supp (𝔸 := 𝔸) q = supp q.1 ∪ supp q.2 := supp_prod q.1 q.2
  have e' : supp (𝔸 := 𝔸) (R.liftP q) = supp (R.lift q.1) ∪ supp q.2 := supp_prod _ _
  rw [e, e', R.supp_lift]

theorem proof_union_supp_liftP (D : Finset 𝔸) (q : Part 𝔸 W Fml) :
    D ∪ supp (R.liftP q) ∪ supp (R.vlift q.1) = D ∪ supp q := by
  rw [R.proof_supp_liftP, Finset.union_assoc,
    Finset.union_eq_left.2 ((R.supp_vlift q.1).trans (supp_fst_subset q))]

variable {R}

omit [Nominal 𝔸 Fml] in
theorem CurIn.proof_mono {V V' : RA.View 𝔸} {D D' : Finset 𝔸} {p : Part 𝔸 Mem Fml}
    (h : R.CurIn V D p) (hV : V ≤ V') (hD : D ⊆ D') : R.CurIn V' D' p :=
  ⟨R.cur_mono h.1 hV, h.2.trans hD⟩

theorem CurIn.proof_join {V : RA.View 𝔸} {D : Finset 𝔸} {p q r : Part 𝔸 Mem Fml}
    (hp : R.CurIn V D p) (hq : R.CurIn V D q) (hj : Join p q r) : R.CurIn V D r :=
  ⟨(R.cur_join hj.1).2 ⟨hp.1, hq.1⟩, by
    rw [R.w1 _ _ _ hj.1]
    exact Finset.union_subset hp.2 hq.2⟩

theorem CurIn.proof_split {V : RA.View 𝔸} {D : Finset 𝔸} {p q r : Part 𝔸 Mem Fml}
    (hr : R.CurIn V D r) (hj : Join p q r) : R.CurIn V D p ∧ R.CurIn V D q := by
  have e := R.w1 _ _ _ hj.1
  obtain ⟨h1, h2⟩ := (R.cur_join hj.1).1 hr.1
  exact ⟨⟨h1, (e ▸ Finset.subset_union_left : supp (𝔸 := 𝔸) p.1 ⊆ supp r.1).trans hr.2⟩,
    ⟨h2, (e ▸ Finset.subset_union_right : supp (𝔸 := 𝔸) q.1 ⊆ supp r.1).trans hr.2⟩⟩

variable (R)

omit [Nominal 𝔸 Fml] in
theorem proof_curIn_tok (V : RA.View 𝔸) (D : Finset 𝔸) {t : Part 𝔸 Mem Fml} (ht : t.1 = emp) :
    R.CurIn V D t := by
  refine ⟨ht ▸ R.cur_emp V, ?_⟩
  rw [ht, NomSepAlg.supp_emp]
  exact Finset.empty_subset D

theorem proof_curIn_liftP (q : Part 𝔸 W Fml) : R.CurIn (R.vlift q.1) (supp q) (R.liftP q) :=
  ⟨R.cur_lift q.1, by
    show supp (𝔸 := 𝔸) (R.lift q.1) ⊆ supp q
    rw [R.supp_lift]
    exact supp_fst_subset q⟩

variable (sem : Fml → Set (Part 𝔸 W Fml)) {X : Type} [Nominal 𝔸 X]

omit [Nominal 𝔸 Fml] in
theorem proof_liftP_mem {Q : Fml} {q : Part 𝔸 W Fml} (hq : q ∈ sem Q) :
    R.liftP q ∈ R.semUp sem Q (R.vlift q.1) :=
  ⟨(R.eraseP_liftP q).symm ▸ hq, R.cur_lift q.1⟩

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem proof_upQ_empty :
    R.upQ (fun _ => (∅ : Set (X × Part 𝔸 W Fml))) = fun _ => ∅ :=
  funext fun _ => Set.eq_empty_iff_forall_notMem.2 fun _ h => h.1

theorem proof_rPrecise_semUp {P : Fml} : RPrecise (R.semUp sem) P ↔ Precise sem P := by
  constructor
  · intro h z p p' hp hp' hs hs'
    have key : ∀ q : Part 𝔸 W Fml, q ∈ sem P → Sub q z →
        ∃ rq : Part 𝔸 Mem Fml, R.eraseP rq = q ∧ rq ∈ R.semUp sem P (R.vlift z.1) ∧
          Sub rq (R.liftP z) := by
      rintro q hq ⟨r, hr⟩
      obtain ⟨r₁, r₂, hj, -, rfl⟩ := R.eraseP_split (r := R.liftP z)
        (by rw [R.eraseP_liftP]; exact hr)
      exact ⟨r₂, rfl, ⟨hq, ((R.cur_join hj.1).1 (R.cur_lift z.1)).2⟩, r₁, hj⟩
    obtain ⟨rp, rfl, hm, hsub⟩ := key p hp hs
    obtain ⟨rp', rfl, hm', hsub'⟩ := key p' hp' hs'
    rw [h (R.vlift z.1) (R.liftP z) rp rp' hm hm' hsub hsub']
  · intro h V z p p' hp hp' hs hs'
    obtain ⟨r, hr⟩ := hs
    obtain ⟨r', hr'⟩ := hs'
    exact R.eraseP_inj_of_sub ⟨r, hr⟩ ⟨r', hr'⟩
      (h (R.eraseP z) _ _ hp.1 hp'.1 ⟨_, R.eraseP_join hr⟩ ⟨_, R.eraseP_join hr'⟩)

variable {sem}

theorem proof_rSafeD_of_safeD {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {D : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} (hc : R.Cur V p.1)
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hs : M.SafeDRev sem Q Sp D c (R.eraseP p)) :
    RSafeD R.MR (R.semUp sem) (R.upQ Q) (R.upS Sp) D V c p := by
  refine RSafeD.coind (R := fun Q' Sp' D V c p => ∃ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
      (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)), Q' = R.upQ Q ∧ Sp' = R.upS Sp ∧
      (∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) ∧ (∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) ∧
      R.Cur V p.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ M.SafeDRev sem Q Sp D c (R.eraseP p)) ?_
    ⟨Q, Sp, rfl, rfl, hQ, hSp, hc, hV, hs⟩
  clear hs hV hc hSp hQ Q Sp D V c p
  rintro _ _ D V c p ⟨Q, Sp, rfl, rfl, hQ, hSp, hc, hV, hs⟩
  have hF := hs.unfold
  -- a thread of the relation, from an SC-safe thread that knows fewer names
  have mk : ∀ (D₀ D' : Finset 𝔸) (V' : RA.View 𝔸) (c' : Tree (thrSigF 𝔸 Fml S).R X)
      (p' : Part 𝔸 Mem Fml), M.SafeDRev sem Q Sp D₀ c' (R.eraseP p') → D₀ ⊆ D' → R.Cur V' p'.1 →
      supp (𝔸 := 𝔸) V' ⊆ D' →
      ∃ (Q₁ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp₁ : Finset 𝔸 → Set (Part 𝔸 W Fml)),
        R.upQ Q = R.upQ Q₁ ∧ R.upS Sp = R.upS Sp₁ ∧
        (∀ D₁ D₂, D₁ ⊆ D₂ → Q₁ D₁ ⊆ Q₁ D₂) ∧ (∀ D₁ D₂, D₁ ⊆ D₂ → Sp₁ D₁ ⊆ Sp₁ D₂) ∧
        R.Cur V' p'.1 ∧ supp (𝔸 := 𝔸) V' ⊆ D' ∧ M.SafeDRev sem Q₁ Sp₁ D' c' (R.eraseP p') :=
    fun D₀ D' V' c' p' h hD hc' hV' =>
      ⟨Q, Sp, rfl, rfl, hQ, hSp, hc', hV', h.weaken hD hQ hSp⟩
  exact
    { sup := hF.sup
      view := hV
      ret := fun x e => ⟨hF.ret x e, hc⟩
      stop := fun κ e => ⟨hF.stop κ e, hc⟩
      base := fun k v κ e g m hj => by
        have h0 : M.step ⟨k, v⟩ (R.erase p.1) ≠ none :=
          (hF.base k v κ e emp (R.erase p.1) (join_emp _)).1
        refine ⟨R.act_safe k v hc hj h0, fun B b V' m' hstep hd => ?_⟩
        obtain ⟨p', hj', hc', -, -⟩ := R.act_cur k v hc hj h0 B b V' m' hstep
        obtain ⟨h', hj'', hr⟩ := (hF.base k v κ e (R.erase g) (R.erase m) (R.erase_join hj)).2 B b
          (R.erase m') (R.act_erase k v V m B b V' m' hstep).1 hd
        obtain rfl : h' = R.erase p' := join_cancel hj'' (R.erase_join hj')
        have e1 : supp (𝔸 := 𝔸) (b, R.erase m') = supp b ∪ supp (R.erase m') := supp_prod _ _
        have e2 : supp (𝔸 := 𝔸) (((b, V'), m') : (S.Ret k × RA.View 𝔸) × Mem) =
            supp b ∪ supp V' ∪ supp m' := by rw [supp_prod, supp_prod]
        refine ⟨p', hj', mk _ _ V' (κ b) (p', p.2) hr ?_ hc' ?_⟩
        · rw [e1, e2]
          exact Finset.union_subset_union (Finset.union_subset_union_right (R.supp_erase m))
            (Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
              ((R.supp_erase m').trans Finset.subset_union_right))
        · rw [e2]
          exact (Finset.subset_union_right.trans Finset.subset_union_left).trans
            Finset.subset_union_right
      fork := fun P Qf κ e => by
        obtain ⟨hP, pc, pp, hpc, hj, h⟩ := hF.fork P Qf κ e
        obtain ⟨rpc, rpp, hjr, rfl, rfl⟩ := R.eraseP_split hj
        obtain ⟨hcc, hcp⟩ := (R.cur_join hjr.1).1 hc
        refine ⟨(R.proof_rPrecise_semUp sem).2 hP, rpc, rpp, ⟨hpc, hcc⟩, hjr, fun a ha =>
          ⟨?_, fun pp' hpp => ?_⟩⟩
        · exact ⟨fun _ => ∅, fun _ => sem Qf, R.proof_upQ_empty.symm, rfl, fun _ _ _ => subset_rfl,
            fun _ _ _ => subset_rfl, hcc, hV.trans (Finset.subset_insert a D), (h a ha).1⟩
        · have hj' := R.eraseP_join hpp
          rw [R.eraseP_hdl] at hj'
          exact mk _ _ V _ pp' ((h a ha).2 _ hj') subset_rfl
            ((R.cur_join hpp.1).2 ⟨hcp, R.cur_emp V⟩) (hV.trans (Finset.subset_insert a D))
      join := fun a κ e => by
        obtain ⟨Qf, p₀, hj, h⟩ := hF.join a κ e
        obtain ⟨rp₀, rh, hjr, rfl, eh⟩ := R.eraseP_split hj
        obtain rfl : rh = hdl Mem a Qf := R.eq_hdl_of_eraseP eh
        obtain ⟨hc₀, -⟩ := (R.cur_join hjr.1).1 hc
        refine ⟨Qf, rp₀, hjr, fun Va pq hpq p' hp' => ?_⟩
        exact mk _ _ _ _ p' (h _ hpq.1 _ (R.eraseP_join hp'))
          ((Finset.union_subset_union_right (R.proof_supp_eraseP pq)).trans Finset.subset_union_left)
          ((R.cur_join hp'.1).2 ⟨R.cur_mono hc₀ (RA.View.le_sup_left V Va),
            R.cur_mono hpq.2 (RA.View.le_sup_right V Va)⟩)
          ((RA.View.supp_sup_subset V Va).trans
            (Finset.union_subset_union (hV.trans Finset.subset_union_left) subset_rfl))
      detach := fun a κ e => by
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
        obtain ⟨rp₀, rh, hjr, rfl, eh⟩ := R.eraseP_split hj
        obtain rfl : rh = hdl Mem a Qf := R.eq_hdl_of_eraseP eh
        obtain ⟨hc₀, -⟩ := (R.cur_join hjr.1).1 hc
        exact ⟨Qf, rp₀, hjr, fun Va pq hpq => R.eq_emp_of_eraseP (he _ hpq.1),
          mk _ _ V _ rp₀ h subset_rfl hc₀ hV⟩
      newlock := fun Rf κ e => by
        obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock Rf κ e
        obtain ⟨rpR, rp₀, hjr, rfl, rfl⟩ := R.eraseP_split hj
        obtain ⟨hcR, hc₀⟩ := (R.cur_join hjr.1).1 hc
        refine ⟨(R.proof_rPrecise_semUp sem).2 hP, rpR, rp₀, ⟨hm, hcR⟩, hjr, fun ℓ hl p' hp' => ?_⟩
        have hj' := R.eraseP_join hp'
        rw [R.eraseP_cell] at hj'
        exact mk _ _ V _ p' (h ℓ hl _ hj') subset_rfl
          ((R.cur_join hp'.1).2 ⟨hc₀, R.cur_emp V⟩) (hV.trans (Finset.subset_insert ℓ D))
      acquire := fun ℓ κ e => by
        obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire ℓ κ e
        obtain ⟨rp₀, rh, hjr, rfl, eh⟩ := R.eraseP_split hj
        obtain rfl : rh = cell Mem ℓ cl := R.eq_cell_of_eraseP eh
        obtain ⟨hc₀, -⟩ := (R.cur_join hjr.1).1 hc
        refine ⟨cl, rp₀, hh, hjr, fun Vl pR hpR p₁ p' h1 h2 => ?_⟩
        have h1' := R.eraseP_join h1
        rw [R.eraseP_cell] at h1'
        have hc₁ : R.Cur V p₁.1 := (R.cur_join h1.1).2 ⟨hc₀, R.cur_emp V⟩
        exact mk _ _ _ _ p' (h _ hpR.1 _ _ h1' (R.eraseP_join h2))
          ((Finset.union_subset_union_right (R.proof_supp_eraseP pR)).trans Finset.subset_union_left)
          ((R.cur_join h2.1).2 ⟨R.cur_mono hc₁ (RA.View.le_sup_left V Vl),
            R.cur_mono hpR.2 (RA.View.le_sup_right V Vl)⟩)
          ((RA.View.supp_sup_subset V Vl).trans
            (Finset.union_subset_union (hV.trans Finset.subset_union_left) subset_rfl))
      release := fun ℓ κ e => by
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', h⟩ := hF.release ℓ κ e
        obtain ⟨rp₀, rh, hjr, rfl, eh⟩ := R.eraseP_split hj
        obtain rfl : rh = cell Mem ℓ cl := R.eq_cell_of_eraseP eh
        obtain ⟨rpR, rp₁, hjr', rfl, rfl⟩ := R.eraseP_split hj'
        obtain ⟨hc₀, -⟩ := (R.cur_join hjr.1).1 hc
        obtain ⟨hcR, hc₁⟩ := (R.cur_join hjr'.1).1 hc₀
        refine ⟨cl, rp₀, rpR, rp₁, hh, (R.proof_rPrecise_semUp sem).2 hpr, hjr, ⟨hm, hcR⟩, hjr',
          fun p' hp' => ?_⟩
        have hp'' := R.eraseP_join hp'
        rw [R.eraseP_cell] at hp''
        exact mk _ _ V _ p' (h _ hp'') subset_rfl ((R.cur_join hp'.1).2 ⟨hc₁, R.cur_emp V⟩) hV
      destroy := fun ℓ κ e => by
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
        obtain ⟨rp₀, rh, hjr, rfl, eh⟩ := R.eraseP_split hj
        obtain rfl : rh = cell Mem ℓ (LCell.full false Rf) := R.eq_cell_of_eraseP eh
        obtain ⟨hc₀, -⟩ := (R.cur_join hjr.1).1 hc
        refine ⟨Rf, rp₀, hjr, fun Vl pR hpR p' hp' => ?_⟩
        exact mk _ _ _ _ p' (h _ hpR.1 _ (R.eraseP_join hp'))
          ((Finset.union_subset_union_right (R.proof_supp_eraseP pR)).trans Finset.subset_union_left)
          ((R.cur_join hp'.1).2 ⟨R.cur_mono hc₀ (RA.View.le_sup_left V Vl),
            R.cur_mono hpR.2 (RA.View.le_sup_right V Vl)⟩)
          ((RA.View.supp_sup_subset V Vl).trans
            (Finset.union_subset_union (hV.trans Finset.subset_union_left) subset_rfl)) }

theorem proof_safeD_of_rSafeD {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} (hc : R.Cur V p.1)
    (hp : supp (𝔸 := 𝔸) p.1 ⊆ D)
    (hs : RSafeD R.MR (R.semUp sem) (R.upQ Q) (R.upS Sp) D V c p) :
    M.SafeDRev sem Q Sp D c (R.eraseP p) := by
  refine ⟨fun Q Sp D c h => ∃ (V : RA.View 𝔸) (p : Part 𝔸 Mem Fml), h = R.eraseP p ∧
      R.CurIn V D p ∧ RSafeD R.MR (R.semUp sem) (R.upQ Q) (R.upS Sp) D V c p,
    ⟨V, p, rfl, ⟨hc, hp⟩, hs⟩, ?_⟩
  clear hs hp hc Q Sp D V c p
  rintro Q Sp D c _ ⟨V, p, rfl, ok, hs⟩
  have hF := hs.unfold
  have hV := hF.view
  exact
    { sup := hF.sup
      ret := fun x e => (hF.ret x e).1
      stop := fun κ e => (hF.stop κ e).1
      base := fun k v κ e g w hj => by
        obtain ⟨m, hjm, rfl⟩ := R.join_of_erase (m₁ := p.1) (m₂ := R.lift g)
          (by rw [R.erase_lift]; exact hj)
        obtain ⟨hnf, hst⟩ := hF.base k v κ e (R.lift g) m hjm
        have h0 : M.step ⟨k, v⟩ (R.erase p.1) ≠ none := fun h =>
          (hF.base k v κ e emp p.1 (join_emp _)).1 (R.act_fault k v V p.1 h)
        refine ⟨fun h => hnf (R.act_fault k v V m h), fun B b w' hstep hd => ?_⟩
        have hsm : supp (𝔸 := 𝔸) m = supp p.1 ∪ supp g := by rw [R.w1 _ _ _ hjm, R.supp_lift]
        have hsw : supp (𝔸 := 𝔸) (R.erase m) = supp (R.erase p.1) ∪ supp g := R.sc_w1 _ _ _ hj
        have hv : supp (𝔸 := 𝔸) v ⊆ D :=
          supp_subset (Machine.supports_arg (S' := thrSigF 𝔸 Fml S) (k := Sum.inl k)
            (Tree.supports_node_act (e ▸ hF.sup)))
        have hBw : Disjoint B (supp (R.erase m)) := hstep.choose_spec.2.2.2
        have hBm : Disjoint B (supp m) := by
          rw [hsm, Finset.disjoint_union_right]
          exact ⟨hd.mono_right ok.2,
            hBw.mono_right (by rw [hsw]; exact Finset.subset_union_right)⟩
        obtain ⟨V', m', hstep', rfl⟩ := R.act_lift k v V m hnf B b w' hstep (hd.mono_right hv)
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
        have eD : D ∪ supp m ∪ supp (((b, V'), m') : (S.Ret k × RA.View 𝔸) × Mem) =
            D ∪ supp (R.erase m) ∪ supp (b, R.erase m') := by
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
        refine ⟨R.erase p'', hje, V', (p'', p.2), rfl, ⟨hc', hpD.trans ?_⟩, hr⟩
        rw [e1]
        exact Finset.union_subset_union Finset.subset_union_left Finset.subset_union_left
      fork := fun P Qf κ e => by
        obtain ⟨hP, pc, pp, hpc, hj, h⟩ := hF.fork P Qf κ e
        obtain ⟨okc, okp⟩ := ok.proof_split hj
        refine ⟨(R.proof_rPrecise_semUp sem).1 hP, R.eraseP pc, R.eraseP pp, hpc.1, R.eraseP_join hj,
          fun a ha => ⟨?_, fun pp' hpp => ?_⟩⟩
        · refine ⟨V, pc, rfl, okc.proof_mono le_rfl (Finset.subset_insert a D), ?_⟩
          rw [R.proof_upQ_empty]
          exact (h a ha).1
        · obtain ⟨rpp', hjr, rfl⟩ := R.join_of_eraseP (p := pp) (q := hdl Mem a Qf)
            (by rw [R.eraseP_hdl]; exact hpp)
          exact ⟨V, rpp', rfl, (okp.proof_join (R.proof_curIn_tok V D rfl) hjr).proof_mono le_rfl
            (Finset.subset_insert a D), (h a ha).2 rpp' hjr⟩
      join := fun a κ e => by
        obtain ⟨Qf, p₀, hj, h⟩ := hF.join a κ e
        have ok₀ := (ok.proof_split hj).1
        refine ⟨Qf, R.eraseP p₀, by have := R.eraseP_join hj; rwa [R.eraseP_hdl] at this,
          fun pq hpq p' hp' => ?_⟩
        obtain ⟨rp', hjr, rfl⟩ := R.join_of_eraseP (p := p₀) (q := R.liftP pq)
          (by rw [R.eraseP_liftP]; exact hp')
        have hr := h (R.vlift pq.1) (R.liftP pq) (R.proof_liftP_mem sem hpq) rp' hjr
        rw [R.proof_union_supp_liftP] at hr
        exact ⟨V ⊔ R.vlift pq.1, rp', rfl,
          (ok₀.proof_mono (RA.View.le_sup_left _ _) Finset.subset_union_left).proof_join
            ((R.proof_curIn_liftP pq).proof_mono (RA.View.le_sup_right _ _) Finset.subset_union_right) hjr,
          hr⟩
      detach := fun a κ e => by
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
        refine ⟨Qf, R.eraseP p₀, by have := R.eraseP_join hj; rwa [R.eraseP_hdl] at this,
          fun pq hpq => ?_, V, p₀, rfl, (ok.proof_split hj).1, h⟩
        calc pq = R.eraseP (R.liftP pq) := (R.eraseP_liftP pq).symm
          _ = R.eraseP emp := by rw [he (R.vlift pq.1) (R.liftP pq) (R.proof_liftP_mem sem hpq)]
          _ = emp := R.eraseP_emp
      newlock := fun Rf κ e => by
        obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock Rf κ e
        have ok₀ := (ok.proof_split hj).2
        refine ⟨(R.proof_rPrecise_semUp sem).1 hP, R.eraseP pR, R.eraseP p₀, hm.1, R.eraseP_join hj,
          fun ℓ hl p' hp' => ?_⟩
        obtain ⟨rp', hjr, rfl⟩ := R.join_of_eraseP (p := p₀) (q := cell Mem ℓ (LCell.full false Rf))
          (by rw [R.eraseP_cell]; exact hp')
        exact ⟨V, rp', rfl, (ok₀.proof_join (R.proof_curIn_tok V D rfl) hjr).proof_mono le_rfl
          (Finset.subset_insert ℓ D), h ℓ hl rp' hjr⟩
      acquire := fun ℓ κ e => by
        obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire ℓ κ e
        have ok₀ := (ok.proof_split hj).1
        refine ⟨cl, R.eraseP p₀, hh, by have := R.eraseP_join hj; rwa [R.eraseP_cell] at this,
          fun pR hpR p₁ p' h1 h2 => ?_⟩
        obtain ⟨rp₁, hjr₁, rfl⟩ := R.join_of_eraseP (p := p₀) (q := cell Mem ℓ (cl.setHeld true))
          (by rw [R.eraseP_cell]; exact h1)
        obtain ⟨rp', hjr, rfl⟩ := R.join_of_eraseP (p := rp₁) (q := R.liftP pR)
          (by rw [R.eraseP_liftP]; exact h2)
        have hr := h (R.vlift pR.1) (R.liftP pR) (R.proof_liftP_mem sem hpR) rp₁ rp' hjr₁ hjr
        rw [R.proof_union_supp_liftP] at hr
        have ok₁ := ok₀.proof_join (R.proof_curIn_tok V D rfl) hjr₁
        exact ⟨V ⊔ R.vlift pR.1, rp', rfl,
          (ok₁.proof_mono (RA.View.le_sup_left _ _) Finset.subset_union_left).proof_join
            ((R.proof_curIn_liftP pR).proof_mono (RA.View.le_sup_right _ _) Finset.subset_union_right) hjr,
          hr⟩
      release := fun ℓ κ e => by
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', h⟩ := hF.release ℓ κ e
        have ok₁ := ((ok.proof_split hj).1.proof_split hj').2
        refine ⟨cl, R.eraseP p₀, R.eraseP pR, R.eraseP p₁, hh, (R.proof_rPrecise_semUp sem).1 hpr,
          by have := R.eraseP_join hj; rwa [R.eraseP_cell] at this, hm.1, R.eraseP_join hj',
          fun p' hp' => ?_⟩
        obtain ⟨rp', hjr, rfl⟩ := R.join_of_eraseP (p := p₁) (q := cell Mem ℓ (cl.setHeld false))
          (by rw [R.eraseP_cell]; exact hp')
        exact ⟨V, rp', rfl, ok₁.proof_join (R.proof_curIn_tok V D rfl) hjr, h rp' hjr⟩
      destroy := fun ℓ κ e => by
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
        have ok₀ := (ok.proof_split hj).1
        refine ⟨Rf, R.eraseP p₀, by have := R.eraseP_join hj; rwa [R.eraseP_cell] at this,
          fun pR hpR p' hp' => ?_⟩
        obtain ⟨rp', hjr, rfl⟩ := R.join_of_eraseP (p := p₀) (q := R.liftP pR)
          (by rw [R.eraseP_liftP]; exact hp')
        have hr := h (R.vlift pR.1) (R.liftP pR) (R.proof_liftP_mem sem hpR) rp' hjr
        rw [R.proof_union_supp_liftP] at hr
        exact ⟨V ⊔ R.vlift pR.1, rp', rfl,
          (ok₀.proof_mono (RA.View.le_sup_left _ _) Finset.subset_union_left).proof_join
            ((R.proof_curIn_liftP pR).proof_mono (RA.View.le_sup_right _ _) Finset.subset_union_right) hjr,
          hr⟩ }

theorem proof_rSafeD_iff {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {D : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} (hc : R.Cur V p.1)
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : supp (𝔸 := 𝔸) p.1 ⊆ D) :
    RSafeD R.MR (R.semUp sem) (R.upQ Q) (R.upS Sp) D V c p ↔
      M.SafeDRev sem Q Sp D c (R.eraseP p) :=
  ⟨R.proof_safeD_of_rSafeD hc hp, R.proof_rSafeD_of_safeD hQ hSp hc hV⟩

theorem proof_rSafeD_iff_const {Q₀ : Set (X × Part 𝔸 W Fml)}
    {S₀ : Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} (hc : R.Cur V p.1)
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : supp (𝔸 := 𝔸) p.1 ⊆ D) :
    RSafeD R.MR (R.semUp sem) (R.upQ fun _ => Q₀) (R.upS fun _ => S₀) D V c p ↔
      M.SafeDRev sem (fun _ => Q₀) (fun _ => S₀) D c (R.eraseP p) :=
  R.proof_rSafeD_iff (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) hc hV hp

theorem proof_rSafeD_iff_names (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (q : Part 𝔸 W Fml), q ∈ sem φ → π • q ∈ sem (π • φ))
    {Q₀ : Set (X × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}
    (hQ : Supports (↑D₀ : Set 𝔸) Q₀) (hS : Supports (↑D₀ : Set 𝔸) S₀)
    (hc : Supports (↑D₀ : Set 𝔸) c) (hp : supp (𝔸 := 𝔸) (R.eraseP p) ⊆ D₀)
    (hcur : R.Cur V p.1) :
    RSafeD R.MR (R.semUp sem) (R.upQ fun _ => Q₀) (R.upS fun _ => S₀)
        (D₀ ∪ (supp V ∪ supp p.1)) V c p ↔
      M.SafeDRev sem (fun _ => Q₀) (fun _ => S₀) D₀ c (R.eraseP p) := by
  have hV : supp (𝔸 := 𝔸) V ⊆ D₀ ∪ (supp V ∪ supp p.1) :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have hpm : supp (𝔸 := 𝔸) p.1 ⊆ D₀ ∪ (supp V ∪ supp p.1) :=
    Finset.subset_union_right.trans Finset.subset_union_right
  rw [R.proof_rSafeD_iff_const hcur hV hpm]
  exact ⟨fun h => (Machine.SafeDRev.forget_names R.sc_equivariant R.sc_w1 hsem hQ hS hc hp h).conseq
      (fun _ _ hy => hy.1) (fun _ _ hy => hy.1),
    fun h => h.weaken Finset.subset_union_left (fun _ _ _ => subset_rfl)
      (fun _ _ _ => subset_rfl)⟩

omit [Nominal 𝔸 X] in
theorem proof_mem_upQ_frame {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {f : Part 𝔸 Mem Fml}
    {D : Finset 𝔸} {x : X} {V : RA.View 𝔸} {pf : Part 𝔸 Mem Fml} :
    (x, V, pf) ∈ R.upQ (Machine.framePostD Q (R.eraseP f)) D ↔
      ∃ p' f', Join p' f' pf ∧ R.eraseP f' = R.eraseP f ∧ (x, V, p') ∈ R.upQ Q D ∧
        R.Cur V f'.1 := by
  constructor
  · rintro ⟨⟨h, hjh, hq⟩, hcur⟩
    obtain ⟨p', f', hj, rfl, ef⟩ := R.eraseP_split hjh
    obtain ⟨h1, h2⟩ := (R.cur_join hj.1).1 hcur
    exact ⟨p', f', hj, ef, ⟨hq, h1⟩, h2⟩
  · rintro ⟨p', f', hj, ef, ⟨hq, h1⟩, h2⟩
    exact ⟨⟨R.eraseP p', ef ▸ R.eraseP_join hj, hq⟩, (R.cur_join hj.1).2 ⟨h1, h2⟩⟩

theorem proof_rSafeD_frame {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {D : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 Mem Fml} (hj : Join p f pf)
    (hc : R.Cur V pf.1) (hp : supp (𝔸 := 𝔸) pf.1 ⊆ D)
    (hs : RSafeD R.MR (R.semUp sem) (R.upQ Q) (R.upS Sp) D V c p) :
    RSafeD R.MR (R.semUp sem) (R.upQ (Machine.framePostD Q (R.eraseP f)))
      (R.upS (Machine.frameStopD Sp (R.eraseP f))) D V c pf := by
  have ok := (CurIn.proof_split (R := R) ⟨hc, hp⟩ hj).1
  exact R.proof_rSafeD_of_safeD
    (Q := Machine.framePostD Q (R.eraseP f)) (Sp := Machine.frameStopD Sp (R.eraseP f))
    (fun D₁ D₂ hD _ hy => hy.imp fun _ hq => ⟨hq.1, hQ D₁ D₂ hD hq.2⟩)
    (fun D₁ D₂ hD _ hy => hy.imp fun _ hq => ⟨hq.1, hSp D₁ D₂ hD hq.2⟩) hc hs.supp_view
    ((R.proof_safeD_of_rSafeD ok.1 ok.2 hs).frame (R.eraseP_join hj))

theorem proof_rSafeD_bind {Y : Type} [Nominal 𝔸 Y]
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hQn : ∀ D x (h : Part 𝔸 W Fml), (x, h) ∈ Q D → supp (𝔸 := 𝔸) h.1 ⊆ D)
    (hQ' : ∀ D₁ D₂, D₁ ⊆ D₂ → Q' D₁ ⊆ Q' D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 Mem Fml} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (hc : R.Cur V p.1)
    (hp : supp (𝔸 := 𝔸) p.1 ⊆ D)
    (hs : RSafeD R.MR (R.semUp sem) (R.upQ Q) (R.upS Sp) D V c p)
    (hk : ∀ D' x V' p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, V', p') ∈ R.upQ Q D' → supp (𝔸 := 𝔸) V' ⊆ D' → supp (𝔸 := 𝔸) p'.1 ⊆ D' →
      RSafeD R.MR (R.semUp sem) (R.upQ Q') (R.upS Sp) D' V' (d x) p') :
    RSafeD R.MR (R.semUp sem) (R.upQ Q') (R.upS Sp) D V (Tree.bind c d) p := by
  refine R.proof_rSafeD_of_safeD hQ' hSp hc hs.supp_view
    (Machine.SafeDRev.bind hd hsd (R.proof_safeD_of_rSafeD hc hp hs) fun D' x h' hD hsup hm => ?_)
  have hn := hQn D' x h' hm
  have hl : supp (𝔸 := 𝔸) (R.liftP h').1 ⊆ D' := by
    show supp (𝔸 := 𝔸) (R.lift h'.1) ⊆ D'
    rw [R.supp_lift]
    exact hn
  have := R.proof_safeD_of_rSafeD (R.cur_lift h'.1) hl
    (hk D' x (R.vlift h'.1) (R.liftP h') hD hsup
      ⟨(R.eraseP_liftP h').symm ▸ hm, R.cur_lift h'.1⟩ ((R.supp_vlift h'.1).trans hn) hl)
  rwa [R.eraseP_liftP] at this

end Over

theorem proof_not_rSafeD_view_mono {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
    (MR : Machine 𝔸 (S.withView 𝔸) Mem) {Fml : Type} [Nominal 𝔸 Fml] (semR : RSem 𝔸 Mem Fml)
    (a : 𝔸) :
    ∃ (Q : RPostQ 𝔸 Mem Fml PUnit) (V V' : RA.View 𝔸), V ≤ V' ∧ supp (𝔸 := 𝔸) V' ⊆ {a} ∧
      RSafeD MR semR Q (fun _ => ∅) {a} V
        (Tree.ret PUnit.unit : Tree (thrSigF 𝔸 Fml S).R PUnit) emp ∧
      ¬ RSafeD MR semR Q (fun _ => ∅) {a} V'
        (Tree.ret PUnit.unit : Tree (thrSigF 𝔸 Fml S).R PUnit) emp := by
  refine ⟨fun _ => {y | y.2.1 = RA.View.zero}, RA.View.zero, RA.View.zero.set a 1,
    RA.View.zero_le _, ?_, ?_, fun h => ?_⟩
  · refine (RA.View.supp_set_subset RA.View.zero a 1).trans ?_
    rw [RA.View.supp_zero]
    exact subset_rfl
  · refine rSafeD_ret_iff.2 ⟨fun π _ => Tree.smul_ret π PUnit.unit, ?_, rfl⟩
    rw [RA.View.supp_zero]
    exact Finset.empty_subset _
  · have e : RA.View.zero.set a 1 = (RA.View.zero : RA.View 𝔸) := (rSafeD_ret_iff.1 h).2.2
    have := congrArg (fun V : RA.View 𝔸 => V.ts a) e
    rw [show (RA.View.zero.set a 1 : RA.View 𝔸).ts a = 1 from RA.View.set_ts_self _ _ _] at this
    exact one_ne_zero this

end RAV

end SSA
