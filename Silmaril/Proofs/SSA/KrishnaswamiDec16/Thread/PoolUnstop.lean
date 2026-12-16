module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnstop.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnstop.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

section Carries

variable {a : 𝔸} {Q : Fml} {ca : Tree (thrSigF 𝔸 Fml S).R X} {pq : Part 𝔸 W Fml}
  {ρ τ : Cfg 𝔸 S W Fml X}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.proof_withTbl (h : Unst a Q ca pq ρ τ) {T : Tbl 𝔸 W Fml} (hT : T.th.val a = ρ.th.val a) :
    Unst a Q ca pq (ρ.withTbl T) (τ.withTbl (T.thSet a (some (Q, .running)))) := by
  have hT' := hT.trans h.th
  obtain ⟨rfl, h2, -, h4, h5⟩ := h
  refine ⟨Cfg.ext' ?_ rfl rfl rfl rfl, h2, FMap.val_insert_self _ _ _, h4, h5⟩
  show T = (T.thIns a (Q, .running)).thIns a (Q, .stopped pq)
  rw [Tbl.thIns_thIns, Tbl.thIns_self hT']

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.proof_setThr (h : Unst a Q ca pq ρ τ) {s : 𝔸} (hs : s ≠ a)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    Unst a Q ca pq (ρ.setThr s c p) (τ.setThr s c p) := by
  obtain ⟨rfl, h2, h3, h4, h5⟩ := h
  exact ⟨Cfg.ext' rfl (congrArg FMap.val (fmap_erase_insert_comm τ.pool hs (c, p)).symm) rfl rfl
    rfl, (FMap.val_insert_of_ne _ hs.symm _).trans h2, h3, h4, h5⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.proof_dropThr (h : Unst a Q ca pq ρ τ) {s : 𝔸} (hs : s ≠ a) :
    Unst a Q ca pq (ρ.dropThr s) (τ.dropThr s) := by
  obtain ⟨rfl, h2, h3, h4, h5⟩ := h
  refine ⟨Cfg.ext' rfl (funext fun b => ?_) rfl rfl rfl,
    (FMap.val_erase_of_ne _ hs.symm).trans h2, h3, h4, h5⟩
  show ((τ.pool.erase a).erase s).val b = ((τ.pool.erase s).erase a).val b
  simp only [FMap.val_erase]
  split_ifs <;> rfl

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.proof_putOut (h : Unst a Q ca pq ρ τ) {s : 𝔸} (hs : s ≠ a) (x : X) (p : Part 𝔸 W Fml) :
    Unst a Q ca pq (ρ.putOut s x p) (τ.putOut s x p) := by
  obtain ⟨rfl, h2, h3, h4, h5⟩ := h
  exact ⟨rfl, h2, h3, h4, (FMap.val_insert_of_ne _ hs.symm _).trans h5⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.proof_dropOut (h : Unst a Q ca pq ρ τ) (s : 𝔸) :
    Unst a Q ca pq (ρ.dropOut s) (τ.dropOut s) := by
  obtain ⟨rfl, h2, h3, h4, h5⟩ := h
  refine ⟨rfl, h2, h3, h4, ?_⟩
  show (τ.out.erase s).val a = none
  rw [FMap.val_erase]
  split_ifs
  · rfl
  · exact h5

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.proof_setTok (h : Unst a Q ca pq ρ τ) {s : 𝔸} (hs : s ≠ a) (Q' : Fml) :
    Unst a Q ca pq (ρ.setTok s Q') (τ.setTok s Q') := by
  obtain ⟨rfl, h2, h3, h4, h5⟩ := h
  exact ⟨Cfg.ext' rfl rfl (congrArg FMap.val (fmap_erase_insert_comm τ.tok hs Q').symm) rfl rfl,
    h2, h3, (FMap.val_insert_of_ne _ hs.symm _).trans h4, h5⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.proof_dropTok (h : Unst a Q ca pq ρ τ) {s : 𝔸} (hs : s ≠ a) :
    Unst a Q ca pq (ρ.dropTok s) (τ.dropTok s) := by
  obtain ⟨rfl, h2, h3, h4, h5⟩ := h
  refine ⟨Cfg.ext' rfl rfl (funext fun b => ?_) rfl rfl, h2, h3,
    (FMap.val_erase_of_ne _ hs.symm).trans h4, h5⟩
  show ((τ.tok.erase a).erase s).val b = ((τ.tok.erase s).erase a).val b
  simp only [FMap.val_erase]
  split_ifs <;> rfl

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.proof_setRest (h : Unst a Q ca pq ρ τ) (r : Part 𝔸 W Fml) :
    Unst a Q ca pq (ρ.setRest r) (τ.setRest r) := by
  obtain ⟨rfl, h2, h3, h4, h5⟩ := h
  exact ⟨rfl, h2, h3, h4, h5⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_unst_carries :
    CarriesTh (Unst (S := S) (X := X) a Q ca pq) (fun s => s ≠ a) a (some (Q, .running)) where
  tbl _ h hT := h.proof_withTbl hT
  setThr c p h hs := h.proof_setThr hs c p
  dropThr h hs := h.proof_dropThr hs
  putOut x p h hs := h.proof_putOut hs x p
  setTok Q' h hs := h.proof_setTok hs Q'
  dropTok h hs := h.proof_dropTok hs

end Carries

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

section Lift

variable {a : 𝔸} {Q : Fml} {ca : Tree (thrSigF 𝔸 Fml S).R X} {pq : Part 𝔸 W Fml}
  {ρ ρ' τ : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml} {B N : Finset 𝔸}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_unstop {s : 𝔸} (h : Step M sem ρ g s B N ρ') (hU : Unst a Q ca pq ρ τ)
    (haB : a ∉ B) (hF : FitsAt sem ρ g z) (hF' : FitsAt sem τ g z') (ez : z'.1 = z.1)
    (er : z'.2.2.2 = z.2.2.2.insert a ⟨Q⟩)
    (hnj : ∀ (b : 𝔸) κ (p p₀ : Part 𝔸 W Fml) (Q' : Fml),
      ρ.pool.val s = some (Tree.node ⟨.inr .join, b⟩ κ, p) → Join p₀ (hdl W b Q') p → b ≠ a)
    (hnd : ∀ (b : 𝔸) κ (p p₀ : Part 𝔸 W Fml) (Q' : Fml),
      ρ.pool.val s = some (Tree.node ⟨.inr .detach, b⟩ κ, p) → Join p₀ (hdl W b Q') p → b ≠ a) :
    ∃ τ', Step M sem τ g s B N τ' ∧ Unst a Q ca pq ρ' τ' := by
  have hsa : s ≠ a := fun e => by
    have h1 := h.mem_pool
    rw [e, FMap.mem_dom_iff, hU.no_thr] at h1
    obtain ⟨_, h2⟩ := h1
    cases h2
  refine Step.carry_th_of proof_unst_carries h hU hsa hU.tbl hsa haB hnj hnd (hU.thr hsa) (hU.tok hsa)
    (fun z₁ hz₁ => ?_) (fun b hb hbp hbo => ?_) (fun c p r' hc hr => ?_)
  · obtain rfl := hz₁.func hF.prod
    refine ⟨z', hF'.prod, ez, fun b hbB hb hb' => ?_⟩
    rw [er, FMap.dom_insert] at hb'
    rcases Finset.mem_insert.1 hb' with e | hb'
    · exact haB (e ▸ hbB)
    · exact hb hb'
  · have hba : b ≠ a := fun e => haB (by rw [hb, e]; exact Finset.mem_singleton_self a)
    exact ⟨fun hm => hbp ((hU.mem_pool hba).1 hm), by rw [hU.out]; exact hbo, hba⟩
  · refine ⟨r', ?_, (hU.proof_dropThr hsa).proof_setRest r'⟩
    obtain ⟨rfl, -⟩ := hU
    exact hr

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Move.proof_unstop {l : MvLbl 𝔸 W Fml X} (hm : Move sem ρ g l ρ' g') (hU : Unst a Q ca pq ρ τ)
    (hg : g.2.1.val a = none) (hmade : a ∉ l.made) :
    ∃ τ', Move sem τ g l τ' g' ∧ Unst a Q ca pq ρ' τ' := by
  cases hm with
  | quiet e => exact ⟨τ, .quiet e, hU⟩
  | @node _ l₀ T' hact hn =>
    have hmade' : a ∉ l₀.made := hmade
    have hnh : ∀ {b : 𝔸} {Q' : Fml} {p₀ : Part 𝔸 W Fml}, Join p₀ (hdl W b Q') g → b ≠ a := by
      rintro b Q' p₀ hj rfl
      have h1 : g.2.1.val b = some ⟨Q'⟩ := hdl_sub ⟨p₀, hj⟩
      rw [hg] at h1
      cases h1
    have hl : l₀.thrOf ≠ some a := by
      cases hact with
      | fork b Q' ha' hj =>
        intro e
        obtain rfl : b = a := Option.some.inj e
        exact hmade' (Finset.mem_singleton_self _)
      | stop b Q' pq' hj hth ha' =>
        intro e
        obtain rfl : b = a := Option.some.inj e
        rw [hU.th] at hth
        cases (Prod.mk.inj (Option.some.inj hth)).2
      | gone b Q' pq' hj hth hpq' =>
        intro e
        obtain rfl : b = a := Option.some.inj e
        rw [hU.th] at hth
        cases hth
      | node hl ha' =>
        cases ha' with
        | fork b Q' hb hj => exact hl.elim
        | stop b Q' pq' hb hpq' hj => exact hl.elim
        | join b Q' pq' hj hb hj' => exact fun e => hnh hj (Option.some.inj e)
        | detach b Q' e' hj hQ' hb he => exact fun e => hnh hj (Option.some.inj e)
        | newlock => exact fun e => nomatch e
        | acquire => exact fun e => nomatch e
        | release => exact fun e => nomatch e
        | destroy => exact fun e => nomatch e
    obtain ⟨hact', hea⟩ := hact.thSet hl (some (Q, .running))
    rw [← hU.tbl] at hact'
    have hnm : l₀.new ⊆ l₀.made := by
      cases l₀ <;> simp [Lbl.new, Lbl.made]
    refine ⟨_, Move.node (σ := τ) hact' (Finset.disjoint_left.2 fun b hb hb' => ?_),
      hU.proof_withTbl hea⟩
    have hba : b ≠ a := fun e => hmade' (hnm (e ▸ hb))
    refine Finset.disjoint_left.1 hn hb ?_
    rcases Finset.mem_union.1 hb' with h1 | h1
    · exact Finset.mem_union_left _ ((hU.mem_pool hba).1 h1)
    · exact Finset.mem_union_right _ (by rw [← hU.out]; exact h1)
  | @cont _ t' x₀ p₀ p₁ ho hr hj =>
    have hta : t' ≠ a := fun e => by
      rw [e, ← hU.out, hU.2.2.2.2] at ho
      cases ho
    have e := hU.tok hta
    rw [← e]
    exact ⟨_, Move.cont (σ := τ) (by rw [hU.out]; exact ho)
      (by
        show Join p₀ (optTok W t' (τ.tok.val t')) p₁
        rw [e]
        exact hr) hj,
      (hU.proof_dropOut t').proof_dropTok hta⟩

end Lift

section Fork

variable {a t : 𝔸} {Q : Fml} {cs ct ca : Tree (thrSigF 𝔸 Fml S).R X}
  {pp pp' px ps : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJThr.proof_stopThr_ahead (h : FJThr a t Q cs ct ca pp pp' px ps σ τ) :
    ((τ.stopThr a Q px).withTbl ((τ.stopThr a Q px).toTbl.thDel a)).setThr t cs ps = σ := by
  refine Cfg.ext' ?_ (funext fun b => ?_) (funext fun b => ?_) h.fj.out h.fj.rest
  · show (τ.toTbl.thIns a (Q, .stopped px)).thDel a = σ.toTbl
    rw [Tbl.thDel_thIns_self, h.fj.tbl, Tbl.thDel_thIns_self, Tbl.thDel_of_none h.fj.na]
  · show ((τ.pool.erase a).insert t (cs, ps)).val b = σ.pool.val b
    rw [FMap.val_insert, FMap.val_erase]
    split_ifs with h1 h2
    · rw [h1, h.thr_s]
    · rw [h2, h.fj.no_a]
    · exact h.fj.thr b h1 h2
  · show (τ.tok.erase a).val b = σ.tok.val b
    rw [FMap.val_erase]
    split_ifs with h1
    · rw [h1, h.fj.no_tok]
    · exact h.fj.tok b h1

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJThr.proof_fits_stopped (h : FJThr a t Q cs ct ca pp pp' px ps σ τ) {g z : Part 𝔸 W Fml}
    (hF : FitsAt sem (τ.stopThr a Q px) g z) :
    ∃ z₁ z', FitsAt sem σ g z₁ ∧ z₁.1 = z.1 ∧ FitsAt sem τ g z' ∧ z'.1 = z.1 ∧
      z'.2.2.2 = z.2.2.2.insert a ⟨Q⟩ := by
  have hth : (τ.stopThr a Q px).th.val a = some (Q, .stopped px) := FMap.val_insert_self _ _ _
  have hna : a ∉ (τ.stopThr a Q px).pool.dom := fun hm => by
    obtain ⟨b, hb⟩ := FMap.mem_dom_iff.1 hm
    rw [show (τ.stopThr a Q px).pool.val a = none from FMap.val_erase_self _ _] at hb
    cases hb
  have hA : AhRD16 sem a t Q px ct cs pp' ps (τ.stopThr a Q px) σ :=
    ⟨(FMap.val_erase_of_ne _ h.ne.symm).trans h.thr_t, fun hm => (hna hm).elim,
      .stopped (hF.good.stopped a Q px hth) hth, h.proof_stopThr_ahead.symm⟩
  obtain ⟨z₁, hF₁, e₁, r₁⟩ := hA.fitsAt h.hd (join_comm h.split) hF
  have haz : a ∉ z₁.2.2.2.dom := by
    rw [r₁]
    exact FMap.not_mem_dom_iff.2 (hF.agree.stopped a Q px hth)
  obtain ⟨z', hF', e', r'⟩ := h.fits_up hF₁ haz
  exact ⟨z₁, z', hF₁, e₁, hF', e'.trans e₁, by rw [r', r₁]⟩

end Fork

end Pool

end SSA
