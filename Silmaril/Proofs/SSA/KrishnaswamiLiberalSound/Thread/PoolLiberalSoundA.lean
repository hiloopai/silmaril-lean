module

public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundA.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLiberalSoundA.lean
   Revision e4af7af9c2c80e8a1127c424e6398732ed3f78bd. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Ve4af7af9.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr stripTok markHeld stripTok_smul stripTok_empty markHeld_empty)
open _root_.SSA.V6807f849.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem proof_stripTok_emp' (P : Finset 𝔸) : stripTok P (emp : Part 𝔸 W Fml) = emp :=
  stripTok_eq_of_disjoint (by rw [tkn_emp]; exact Finset.disjoint_empty_left _)

theorem TAct.proof_restrictS {T₀ T₀' T T' : Tbl 𝔸 W Fml} {g g' gf g'f : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} {P : Finset 𝔸} (h₀ : TAct sem T₀ g l T₀' g') (h : TAct sem T gf l T' g'f)
    (hsub : Sub (stripTok P g) gf) (hn : (Lbl.ent l) ∉ P) : TAct sem T g l T' g' := by
  have hh : ∀ Q : Fml, stripTok P (hdl W (Lbl.ent l) Q) = hdl W (Lbl.ent l) Q := fun Q =>
    stripTok_eq_of_disjoint (Finset.disjoint_of_subset_left (tkn_hdl _ _).subset
      (Finset.disjoint_singleton_left.2 hn))
  have hc : ∀ c : LCell Fml, stripTok P (cell W (Lbl.ent l) c) = cell W (Lbl.ent l) c := fun c =>
    stripTok_eq_of_disjoint (Finset.disjoint_of_subset_left (tkn_cell _ _).subset
      (Finset.disjoint_singleton_left.2 hn))
  have hs : ∀ {x y : Part 𝔸 W Fml}, Join y x g → stripTok P x = x → Sub x gf := by
    intro x y hx e
    have h1 := stripTok_join (P := P) hx
    rw [e] at h1
    exact Sub.trans (Sub.of_join_right h1) hsub
  cases h₀ with
  | fork a Q ha hj =>
    obtain ⟨ha', -, rfl⟩ := h.fork_inv
    exact .fork a Q ha' hj
  | stop a Q pq ha hpq hj =>
    obtain ⟨Q', ha', hpq', -, rfl⟩ := h.stop_inv
    exact .stop a Q' pq ha' hpq' hj
  | join a Q pq hj ha hj' =>
    simp only [Lbl.ent] at hh
    obtain ⟨Q', p₀, hjf, ha', -, rfl⟩ := h.join_inv
    obtain rfl : Q = Q' := Excl.mk.inj (Option.some.inj
      ((hdl_sub (hs hj (hh Q))).symm.trans (hdl_sub (Sub.of_join_right hjf))))
    exact .join a Q pq hj ha' hj'
  | detach a Q e hj hQ ha he =>
    simp only [Lbl.ent] at hh
    obtain ⟨Q', e', hjf, -, ha', he', rfl⟩ := h.detach_inv
    obtain rfl : Q = Q' := Excl.mk.inj (Option.some.inj
      ((hdl_sub (hs hj (hh Q))).symm.trans (hdl_sub (Sub.of_join_right hjf))))
    exact .detach a Q e' hj hQ ha' he'
  | newlock ℓ R pR hP hl hpR hj hj' =>
    obtain ⟨p₀, -, hl', -, -, -, rfl⟩ := h.newlock_inv
    exact .newlock ℓ R pR hP hl' hpR hj hj'
  | acquire ℓ cl r hh' hj hl hj₁ hj' =>
    simp only [Lbl.ent] at hc
    obtain ⟨cl', p₀, p₁, -, hjf, hl', -, -, rfl⟩ := h.acquire_inv
    obtain ⟨cz, hcz, -⟩ := cell_sub (Sub.of_join_right hjf)
    have hfml : cl.fml = cl'.fml :=
      (cell_sub_fml (hs hj (hc cl)) hcz).1.symm.trans (cell_sub_fml (Sub.of_join_right hjf) hcz).1
    rw [← hfml] at hl' ⊢
    exact .acquire ℓ cl r hh' hj hl' hj₁ hj'
  | release ℓ cl pR hh' hj hl hpR hj₀ hj' =>
    simp only [Lbl.ent] at hc
    obtain ⟨cl', p₀, p₁, -, hjf, hl', -, -, -, rfl⟩ := h.release_inv
    obtain ⟨cz, hcz, -⟩ := cell_sub (Sub.of_join_right hjf)
    have hfml : cl.fml = cl'.fml :=
      (cell_sub_fml (hs hj (hc cl)) hcz).1.symm.trans (cell_sub_fml (Sub.of_join_right hjf) hcz).1
    rw [← hfml] at hl' ⊢
    exact .release ℓ cl pR hh' hj hl' hpR hj₀ hj'
  | destroy ℓ R r hj hl hj' =>
    simp only [Lbl.ent] at hc
    obtain ⟨R', p₀, hjf, hl', -, rfl⟩ := h.destroy_inv
    obtain rfl : R = R' := congrArg LCell.fml (Option.some.inj
      ((cell_full_sub (hs hj (hc _))).symm.trans (cell_full_sub (Sub.of_join_right hjf))))
    exact .destroy ℓ R r hj hl' hj'

theorem Cfg.proof_prod_reenv {σ : Cfg 𝔸 S W Fml X} {a b c x y : Part 𝔸 W Fml}
    (hx : BigJoin (σ.part a) σ.slots x) (hy : BigJoin (σ.part b) σ.slots y)
    (h1 : c.1 = b.1) (h2 : c.2 = a.2) :
    BigJoin (σ.part c) σ.slots ((y.1, x.2) : Part 𝔸 W Fml) := by
  obtain ⟨R, hR, hj⟩ := Cfg.take_env hx
  obtain ⟨R', hR', hj'⟩ := Cfg.take_env hy
  obtain rfl := (Cfg.env_others (g' := a) hR').func hR
  refine BigJoin.of_take Cfg.env_mem_slots (Cfg.env_others hR) ?_
  obtain ⟨-, a1, a2, a3⟩ := part_join_iff.1 hj
  obtain ⟨b0, -, -, -⟩ := part_join_iff.1 hj'
  refine part_join_iff.2 ⟨show Join c.1 R'.1 y.1 by rw [h1]; exact b0, ?_, ?_, ?_⟩
  · show Join c.2.1 R'.2.1 x.2.1
    rw [show c.2.1 = a.2.1 from congrArg Prod.fst h2]; exact a1
  · show Join c.2.2.1 R'.2.2.1 x.2.2.1
    rw [show c.2.2.1 = a.2.2.1 from congrArg (fun t => t.2.1) h2]; exact a2
  · show Join c.2.2.2 R'.2.2.2 x.2.2.2
    rw [show c.2.2.2 = a.2.2.2 from congrArg (fun t => t.2.2) h2]; exact a3

theorem TokRel.proof_of_eq {σ σ' : Cfg 𝔸 S W Fml X} {z z' : Part 𝔸 W Fml}
    (hz : z'.2.2.2 = z.2.2.2) (hth : ∀ a, σ'.th.val a = none → σ.th.val a = none) :
    TokRel sem σ σ' z z' := fun a x hx hn => Or.inl ⟨by rw [← hz]; exact hx, hth a hn⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_runs {σ σ' : Cfg 𝔸 S W Fml X} {g z z' : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hF : FitsAt sem σ g z)
    (hz' : BigJoin (σ'.part g) σ'.slots z') : TokRel sem σ σ' z z' := by
  cases h with
  | @base k v κ p e z₀ B b w' h' ht he hpe hact hj' =>
    obtain ⟨E, hE, hpE⟩ := Cfg.take_thr hF.prod ht
    obtain rfl := he.func hE
    obtain ⟨e', he', hpe'⟩ := Cfg.take_thr hz' (FMap.val_insert_self _ _ _)
    obtain rfl := (Cfg.setThr_others.1 he').func he
    exact TokRel.proof_of_eq (congrArg (fun x => x.2.2) (snd_join_eq hpe' hpE rfl)) fun _ h => h
  | @fork P Q κ p pc pp pp' z₀ a T' ht hP hpc hsplit hap hao hact hz₀ haz =>
    obtain rfl := hF.prod.func hz₀
    have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
    have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
    have has : Slot.thr a ∉ σ.slots := fun h => hap (Cfg.thr_mem_slots.1 h)
    obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
    rw [Cfg.part_thr_of ht] at hpE
    obtain ⟨E', hE', hpp⟩ := join_assoc (join_comm hsplit) hpE
    let σ₁ : Cfg 𝔸 S W Fml X :=
      (σ.setThr a (κ (Sum.inr PUnit.unit)) pc).setThr t (κ (Sum.inl a)) pp
    have hts₁ : Slot.thr t ∈ (σ.setThr a (κ (Sum.inr PUnit.unit)) pc).slots := by
      rw [Cfg.slots_setThr]
      exact Finset.mem_insert_of_mem hts
    have hF₁ : FitsAt sem σ₁ g z := by
      refine ⟨?_, hF.agree, hF.good, ?_⟩
      · show BigJoin (((σ.setThr a _ pc).setThr t _ pp).part g)
          ((σ.setThr a _ pc).setThr t _ pp).slots z
        rw [Cfg.part_setThr, Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hts₁,
          Cfg.slots_setThr]
        exact BigJoin.add2 hts has hE hE' hpp
      · show Disjoint ((σ.pool.insert a _).insert t _).dom σ.out.dom
        rw [FMap.dom_insert, FMap.dom_insert, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem htm)]
        exact Finset.disjoint_insert_left.2 ⟨hao, hF.out⟩
    have ht₁ : σ₁.pool.val t = some (κ (Sum.inl a), pp) := FMap.val_insert_self _ _ _
    have htm₁ : t ∈ σ₁.pool.dom := FMap.mem_dom_of_eq_some ht₁
    obtain ⟨z', hz'', -, hzr, -⟩ := TAct.fitsAt (σ := σ₁) hact hF₁ (i := .thr t)
      (Cfg.thr_mem_slots.2 htm₁) (fun _ => by simp) (fun _ => by simp) (Cfg.part_thr_of ht₁)
    have e := Cfg.setThr_setThr ((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl T') t
      (κ (Sum.inl a)) (κ (Sum.inl a)) pp pp'
    have htm' : Slot.thr t ∈ (σ₁.withTbl T').slots := Cfg.thr_mem_slots.2 htm₁
    have hz₁ : BigJoin (((σ₁.withTbl T').setThr t (κ (Sum.inl a)) pp').part g)
        ((σ₁.withTbl T').setThr t (κ (Sum.inl a)) pp').slots z' := by
      rw [Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem htm']
      exact hz''
    have haz' : a ∉ z'.2.2.2.dom := by rw [hzr]; exact haz
    have hat : Slot.tok a ∉ ((σ₁.withTbl T').setThr t (κ (Sum.inl a)) pp').slots := fun hm => by
      have hm₀ := Cfg.tok_mem_slots.1 hm
      have hm' : a ∈ σ.tok.dom := hm₀
      obtain ⟨Q', hQ'⟩ := FMap.mem_dom_iff.1 hm'
      obtain ⟨r, -, hr⟩ := hF.prod.take (Cfg.tok_mem_slots.2 hm')
      rw [Cfg.part_tok_of hQ'] at hr
      exact haz (FMap.mem_dom_of_eq_some (runTok_sub ⟨r, join_comm hr⟩))
    have hfin : BigJoin (((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl T').setThr t
        (κ (Sum.inl a)) pp').setTok a Q).part g)
        ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl T').setThr t
        (κ (Sum.inl a)) pp').setTok a Q).slots
        ((z'.1, z'.2.1, z'.2.2.1, z'.2.2.2.insert a ⟨Q⟩) : Part 𝔸 W Fml) := by
      rw [Cfg.part_setTok, Cfg.slots_setTok, ← e]
      exact BigJoin.put hat hz₁ (join_comm (join_runTok_of_not_mem Q haz'))
    obtain rfl := hz'.func hfin
    obtain ⟨-, -, rfl⟩ := hact.fork_inv
    intro b x hx hn
    have hba : b ≠ a := by
      rintro rfl
      have : (σ.th.insert b (Q, .running)).val b = none := hn
      rw [FMap.val_insert_self] at this
      cases this
    refine Or.inl ⟨?_, ?_⟩
    · have := hx
      simp only [FMap.val_insert_of_ne _ hba] at this
      rw [← hzr]; exact this
    · have : (σ.th.insert a (Q, .running)).val b = none := hn
      rwa [FMap.val_insert_of_ne _ hba] at this
  | @stop κ p Q ht htok hth hpQ =>
    obtain rfl := hz'.func (Cfg.prod_stop_own hF.prod ht hth htok)
    intro b x hx hn
    have hbt : b ≠ t := by
      rintro rfl
      have : (FMap.erase z.2.2.2 b).val b = some x := hx
      rw [FMap.val_erase_self] at this
      cases this
    refine Or.inl ⟨?_, ?_⟩
    · have : (FMap.erase z.2.2.2 t).val b = some x := hx
      rwa [FMap.val_erase_of_ne _ hbt] at this
    · have : (σ.th.insert t (Q, .stopped p)).val b = none := hn
      rwa [FMap.val_insert_of_ne _ hbt] at this
  | @stopRest κ p r' Q ht htok hpQ hth hr =>
    obtain ⟨r'', hr'', hb⟩ := Cfg.prod_stopRest hF.prod ht htok
    obtain rfl := join_func hr hr''
    obtain rfl := hz'.func hb
    intro b x hx hn
    have hbt : b ≠ t := by
      rintro rfl
      have : (FMap.erase z.2.2.2 b).val b = some x := hx
      rw [FMap.val_erase_self] at this
      cases this
    refine Or.inl ⟨?_, hn⟩
    have : (FMap.erase z.2.2.2 t).val b = some x := hx
    rwa [FMap.val_erase_of_ne _ hbt] at this
  | @ret x p ht =>
    have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
    have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
    have hto : t ∉ σ.out.dom := Finset.disjoint_left.1 hF.out htm
    have hos : Slot.out t ∉ σ.slots := fun h => hto (Cfg.out_mem_slots.1 h)
    have hm := BigJoin.move hts hos hF.prod
    rw [Cfg.part_thr_of ht] at hm
    have hm' : BigJoin (((σ.dropThr t).putOut t x p).part g) ((σ.dropThr t).putOut t x p).slots z := by
      rw [Cfg.part_putOut, Cfg.slots_putOut, Cfg.part_dropThr, Cfg.slots_dropThr]
      exact hm
    obtain rfl := hz'.func hm'
    exact TokRel.proof_of_eq rfl fun _ h => h
  | @join a κ p pq p' T' ht hact =>
    obtain ⟨z₁, hz₁, -, hzr⟩ := hact.fitsAt_thr_fst trivial hF ht (κ PUnit.unit)
    obtain rfl := hz'.func hz₁.prod
    obtain ⟨Q, p₀, -, hth, -, rfl⟩ := hact.join_inv
    intro b x hx hn
    by_cases hba : b = a
    · subst hba
      have h0 := hF.agree.stopped b Q pq hth
      rw [hzr, h0] at hx
      cases hx
    · refine Or.inl ⟨by rw [← hzr]; exact hx, ?_⟩
      have : (σ.th.erase a).val b = none := hn
      rwa [FMap.val_erase_of_ne _ hba] at this
  | @detach a κ p p' T' ht hact =>
    obtain ⟨z₁, hz₁, -, hzr⟩ := hact.fitsAt_thr_fst trivial hF ht (κ PUnit.unit)
    obtain rfl := hz'.func hz₁.prod
    obtain ⟨Q, e, -, hQ, hth, -, rfl⟩ := hact.detach_inv
    intro b x hx hn
    by_cases hba : b = a
    · subst hba
      cases e with
      | running =>
        have h0 := hF.agree.runs b Q hth
        rw [hzr, h0] at hx
        obtain rfl := Option.some.inj hx
        exact Or.inr hQ
      | stopped q =>
        have h0 := hF.agree.stopped b Q q hth
        rw [hzr, h0] at hx
        cases hx
    · refine Or.inl ⟨by rw [← hzr]; exact hx, ?_⟩
      have : (σ.th.erase a).val b = none := hn
      rwa [FMap.val_erase_of_ne _ hba] at this
  | @newlock Rf κ p r p' ℓ T' ht hact =>
    obtain ⟨z₁, hz₁, -, hzr⟩ := hact.fitsAt_thr_fst trivial hF ht (κ ℓ)
    obtain rfl := hz'.func hz₁.prod
    obtain ⟨-, -, -, -, -, -, rfl⟩ := hact.newlock_inv
    exact TokRel.proof_of_eq hzr fun _ h => h
  | @acquire ℓ κ p r p' T' ht hact =>
    obtain ⟨z₁, hz₁, -, hzr⟩ := hact.fitsAt_thr_fst trivial hF ht (κ PUnit.unit)
    obtain rfl := hz'.func hz₁.prod
    cases hact
    exact TokRel.proof_of_eq hzr fun _ h => h
  | @release ℓ κ p r p' T' ht hact =>
    obtain ⟨z₁, hz₁, -, hzr⟩ := hact.fitsAt_thr_fst trivial hF ht (κ PUnit.unit)
    obtain rfl := hz'.func hz₁.prod
    cases hact
    exact TokRel.proof_of_eq hzr fun _ h => h
  | @destroy ℓ κ p r p' T' ht hact =>
    obtain ⟨z₁, hz₁, -, hzr⟩ := hact.fitsAt_thr_fst trivial hF ht (κ PUnit.unit)
    obtain rfl := hz'.func hz₁.prod
    cases hact
    exact TokRel.proof_of_eq hzr fun _ h => h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_tok_dom {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') : σ'.tok.dom ⊆ σ.tok.dom ∪ B := by
  intro a ha
  cases h with
  | base _ _ _ _ _ => exact Finset.mem_union_left _ ha
  | fork _ _ _ _ _ _ _ _ _ =>
    simp only [Cfg.setThr, Cfg.setTok, Cfg.withTbl, FMap.dom_insert, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    tauto
  | stop _ _ _ _ =>
    simp only [Cfg.dropThr, Cfg.dropTok, Cfg.withTbl, FMap.dom_erase, Finset.mem_union,
      Finset.mem_erase] at ha ⊢
    tauto
  | stopRest _ _ _ _ _ =>
    simp only [Cfg.dropThr, Cfg.dropTok, Cfg.setRest, FMap.dom_erase, Finset.mem_union,
      Finset.mem_erase] at ha ⊢
    tauto
  | ret _ => exact Finset.mem_union_left _ ha
  | join _ _ => exact Finset.mem_union_left _ ha
  | detach _ _ => exact Finset.mem_union_left _ ha
  | newlock _ _ => exact Finset.mem_union_left _ ha
  | acquire _ _ => exact Finset.mem_union_left _ ha
  | release _ _ => exact Finset.mem_union_left _ ha
  | destroy _ _ => exact Finset.mem_union_left _ ha

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Cfg.proof_setRest_coreA (σ : Cfg 𝔸 S W Fml X) (r : Part 𝔸 W Fml) :
    (((σ.setRest r).slots.erase .env).erase .rest) = ((σ.slots.erase .env).erase .rest) ∧
      ∀ i ∈ ((σ.slots.erase .env).erase .rest), (σ.setRest r).part emp i = σ.part emp i := by
  refine ⟨by rw [Cfg.slots_setRest], fun i hi => ?_⟩
  have h1 := Finset.ne_of_mem_erase hi
  rw [Cfg.part_setRest, Function.update_of_ne h1]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FitsAt.proof_shiftIn {σ : Cfg 𝔸 S W Fml X} {g F gF z : Part 𝔸 W Fml}
    (hF : FitsAt sem σ gF z) (hj : Join g F gF) :
    ∃ r₂, Join σ.rest F r₂ ∧ FitsAt sem (σ.setRest r₂) g z := by
  obtain ⟨R₁, t, h1, h2, h3⟩ := Cfg.bj_decomp hF.prod
  obtain ⟨r₂, u, hr, hu, hz⟩ := join_4 (join_comm hj) h2 h3
  obtain ⟨v, hv, hv'⟩ := join_assoc hu (join_comm hz)
  obtain ⟨core, hcore⟩ := Cfg.proof_setRest_coreA σ r₂
  refine ⟨r₂, join_comm hr, ⟨Cfg.bj_comp (σ := σ.setRest r₂) (by
    rw [core]; exact h1.congr fun i hi => (hcore i hi).symm) (join_comm hv) hv',
    hF.agree, hF.good, hF.out⟩⟩

end

theorem proof_stripTok_fst' {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml]
    (P : Finset 𝔸) (g : Part 𝔸 W Fml) : (stripTok P g).1 = g.1 := rfl

theorem Tbl.Agree.proof_of_snd {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml]
    {T : Tbl 𝔸 W Fml} {z z' : Part 𝔸 W Fml} (h : T.Agree z)
    (e : z'.2 = z.2) : T.Agree z' := by
  obtain ⟨w, a, b, c⟩ := z
  obtain ⟨w', a', b', c'⟩ := z'
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact ⟨h.hdls, h.cells, h.runs, h.stopped⟩

theorem FitsAt.proof_reenv {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml} (h : FitsAt sem σ g z)
    (hz : BigJoin (σ.part g') σ.slots z') (e : z'.2 = z.2) : FitsAt sem σ g' z' :=
  ⟨hz, Tbl.Agree.proof_of_snd h.agree e, h.good, h.out⟩

theorem Cfg.proof_whole_snd {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml} (he : g.2 = g'.2)
    (hz : BigJoin (σ.part g) σ.slots z) (hz' : BigJoin (σ.part g') σ.slots z') : z.2 = z'.2 := by
  refine (bigJoin_snd hz).func ((bigJoin_snd hz').congr fun i _ => ?_)
  cases i with
  | env => exact he.symm
  | _ => rfl

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

theorem TAct.proof_tokRel_plain {T T' : Tbl 𝔸 W Fml} {p p' z z' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hl : l.plain) (hA : T.Agree z) (hz : z'.2.2.2 = z.2.2.2) :
    ∀ (a : 𝔸) (x : Excl Fml), z'.2.2.2.val a = some x → T'.th.val a = none →
      (z.2.2.2.val a = some x ∧ T.th.val a = none) ∨ ∀ q ∈ sem x.val, q = emp := by
  intro b x hx hn
  rw [hz] at hx
  cases h with
  | fork _ _ _ _ => exact hl.elim
  | stop _ _ _ _ _ _ => exact hl.elim
  | join a Q pq hj ha hj' =>
    by_cases hba : b = a
    · subst hba
      rw [hA.stopped b Q pq ha] at hx
      cases hx
    · refine Or.inl ⟨hx, ?_⟩
      have : (T.th.erase a).val b = none := hn
      rwa [FMap.val_erase_of_ne _ hba] at this
  | detach a Q e hj hQ ha he =>
    by_cases hba : b = a
    · subst hba
      cases e with
      | running =>
        rw [hA.runs b Q ha] at hx
        obtain rfl := Option.some.inj hx
        exact Or.inr hQ
      | stopped q =>
        rw [hA.stopped b Q q ha] at hx
        cases hx
    · refine Or.inl ⟨hx, ?_⟩
      have : (T.th.erase a).val b = none := hn
      rwa [FMap.val_erase_of_ne _ hba] at this
  | newlock _ _ _ _ _ _ _ _ => exact Or.inl ⟨hx, hn⟩
  | acquire _ _ _ _ _ _ _ _ => exact Or.inl ⟨hx, hn⟩
  | release _ _ _ _ _ _ _ _ _ => exact Or.inl ⟨hx, hn⟩
  | destroy _ _ _ _ _ _ => exact Or.inl ⟨hx, hn⟩

end

theorem EAct.proof_fitsAt_runs {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 X]
    {σ : Cfg 𝔸 S W Fml X} {g z g' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml} (h : EAct sem σ.toTbl g l T' g') (hF : FitsAt sem σ g z)
    (hfk : ∀ a Q, l = .fork a Q → a ∉ z.2.2.2.dom) :
    ∃ z', FitsAt sem (σ.withTbl T') g' z' ∧ TokRel sem σ (σ.withTbl T') z z' := by
  cases h with
  | node hl h1 =>
    obtain ⟨z', hz', hA, hzr, -⟩ := h1.fitsAt hF (i := .env) Cfg.env_mem_slots (fun _ => by simp)
      (fun _ => by simp) rfl
    rw [Lbl.adj_plain hl] at hA
    refine ⟨z', ⟨?_, hA, h1.good hF.good, hF.out⟩, TAct.proof_tokRel_plain h1 hl hF.agree hzr⟩
    rw [Cfg.part_env (σ.withTbl T') g g']
    exact hz'
  | gone a Q pq hj hth hq =>
    obtain ⟨R, hR, hgR⟩ := Cfg.take_env hF.prod
    obtain ⟨u, hu, hgu⟩ := join_assoc (join_comm hj) hgR
    have eu : u = (z.1, z.2.1, z.2.2.1, z.2.2.2.erase a) := join_runTok_eq hgu
    refine ⟨u, ⟨BigJoin.of_take Cfg.env_mem_slots (Cfg.env_others hR) hu, ?_, hF.good, hF.out⟩, ?_⟩
    · rw [eu]
      exact hF.agree.runDel fun Q' h' => by
        have h'' : σ.th.val a = some (Q', .running) := h'
        rw [hth] at h''
        cases h''
    · subst eu
      intro b x hx hn
      have hba : b ≠ a := by
        rintro rfl
        have : (FMap.erase z.2.2.2 b).val b = some x := hx
        rw [FMap.val_erase_self] at this
        cases this
      have : (FMap.erase z.2.2.2 a).val b = some x := hx
      rw [FMap.val_erase_of_ne _ hba] at this
      exact Or.inl ⟨this, hn⟩
  | stop a Q pq hj hth h1 =>
    obtain ⟨r₂, hr₂, hF₂⟩ := FitsAt.proof_shiftIn hF hj
    obtain ⟨z', hz', hA, hzt, -⟩ := TAct.fitsAt (σ := σ.setRest r₂) h1 hF₂ (i := .env) Cfg.env_mem_slots
      (fun _ => by simp) (fun _ => by simp) rfl
    rw [← Cfg.part_env] at hz'
    obtain ⟨R₁, t, h1', h2', h3'⟩ := Cfg.bj_decomp hz'
    have h2'' : Join r₂ R₁ t := h2'
    obtain ⟨t₀, ht₀, ht₀'⟩ := join_xchg hr₂ h2''
    obtain ⟨z₀, hz₀, hz₀'⟩ := join_assoc' h3' ht₀'
    have ez : z₀ = (z'.1, z'.2.1, z'.2.2.1, z'.2.2.2.erase a) := join_runTok_eq (join_comm hz₀')
    obtain ⟨core, hcore⟩ := Cfg.proof_setRest_coreA (σ.withTbl T') r₂
    obtain ⟨Q₀, -, -, -, rfl⟩ := h1.stop_inv
    refine ⟨z₀, ⟨Cfg.bj_comp (σ := σ.withTbl _) (by
      have := h1'
      rw [show ((σ.setRest r₂).withTbl (σ.toTbl.thIns a (Q₀, .stopped pq))) =
        (σ.withTbl (σ.toTbl.thIns a (Q₀, .stopped pq))).setRest r₂ from rfl, core] at this
      exact this.congr fun i hi => (hcore i hi)) ht₀ hz₀, ?_, h1.good hF.good, hF.out⟩, ?_⟩
    · rw [ez]
      exact hA
    · subst ez
      intro b x hx hn
      have hba : b ≠ a := by
        rintro rfl
        have : (FMap.erase z'.2.2.2 b).val b = some x := hx
        rw [FMap.val_erase_self] at this
        cases this
      have h0 : (FMap.erase z'.2.2.2 a).val b = some x := hx
      rw [FMap.val_erase_of_ne _ hba, hzt] at h0
      refine Or.inl ⟨h0, ?_⟩
      have : (σ.th.insert a (Q₀, .stopped pq)).val b = none := hn
      rwa [FMap.val_insert_of_ne _ hba] at this
  | fork a Q h1 hj =>
    obtain ⟨z', hz', hA, hzt, -⟩ := TAct.fitsAt h1 hF (i := .env) Cfg.env_mem_slots
      (fun _ => by simp) (fun _ => by simp) rfl
    rw [← Cfg.part_env] at hz'
    obtain ⟨R, hR, hgR⟩ := Cfg.take_env hz'
    have ha : a ∉ z'.2.2.2.dom := by rw [hzt]; exact hfk a Q rfl
    have hj' := join_runTok_of_not_mem Q ha
    obtain ⟨u, hu, hu'⟩ := join_assoc hgR hj'
    obtain ⟨v, hv, hv'⟩ := join_assoc' hu' (join_comm hu)
    obtain rfl : v = g' := join_func hv hj
    obtain ⟨-, -, rfl⟩ := h1.fork_inv
    refine ⟨_, ⟨BigJoin.of_take Cfg.env_mem_slots (Cfg.env_others hR) hv', hA, h1.good hF.good,
      hF.out⟩, ?_⟩
    intro b x hx hn
    have hba : b ≠ a := by
      rintro rfl
      have : (σ.th.insert b (Q, .running)).val b = none := hn
      rw [FMap.val_insert_self] at this
      cases this
    have h0 : (FMap.insert z'.2.2.2 a ⟨Q⟩).val b = some x := hx
    rw [FMap.val_insert_of_ne _ hba, hzt] at h0
    refine Or.inl ⟨h0, ?_⟩
    have : (σ.th.insert a (Q, .running)).val b = none := hn
    rwa [FMap.val_insert_of_ne _ hba] at this

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem LooseAt.proof_of_tokRel {P P' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {z z' : Part 𝔸 W Fml}
    (h : LooseAt sem P σ z) (hr : TokRel sem σ σ' z z') (hPP : P ⊆ P')
    (hfresh : ∀ (a : 𝔸) (Q : Fml), z.2.2.2.val a = some ⟨Q⟩ → ∀ p ∈ sem Q,
      Disjoint (tkn p) (P' \ P)) : LooseAt sem P' σ' z' := by
  intro a Q hz haP hth p hp
  rcases hr a ⟨Q⟩ hz hth with ⟨hz0, hth0⟩ | hemp
  · have h1 := h a Q hz0 (fun h' => haP (hPP h')) hth0 p hp
    rw [← Finset.union_sdiff_of_subset hPP, stripTok_union_fresh (hfresh a Q hz0 p hp)]
    exact h1
  · obtain rfl := hemp p hp
    exact proof_stripTok_emp' P'

end

end SSA.Ve4af7af9.SC.Pool
