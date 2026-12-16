module

public import Silmaril.SSA.Krishnaswami.Thread.PoolFit.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolFit.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

namespace Tbl

variable {T : Tbl 𝔸 W Fml} {z : Part 𝔸 W Fml}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Agree.proof_thIns (h : T.Agree z) (a : 𝔸) (Q : Fml) :
    (T.thIns a (Q, .running)).Agree
      ((z.1, z.2.1.insert a ⟨Q⟩, z.2.2.1, z.2.2.2.insert a ⟨Q⟩) : Part 𝔸 W Fml) where
  hdls a' := by
    by_cases ha : a' = a
    · subst ha
      simp [Tbl.thIns]
    · show (z.2.1.insert a ⟨Q⟩).val a' = ((T.th.insert a (Q, .running)).val a').map _
      rw [FMap.val_insert_of_ne _ ha, FMap.val_insert_of_ne _ ha]
      exact h.hdls a'
  cells := h.cells
  runs a' Q' hv := by
    by_cases ha : a' = a
    · subst ha
      rw [show (T.thIns a' (Q, .running)).th.val a' = some (Q, .running) from
        FMap.val_insert_self _ _ _] at hv
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hv)
      exact FMap.val_insert_self _ _ _
    · rw [show (T.thIns a (Q, .running)).th.val a' = T.th.val a' from
        FMap.val_insert_of_ne _ ha _] at hv
      show (z.2.2.2.insert a ⟨Q⟩).val a' = _
      rw [FMap.val_insert_of_ne _ ha]
      exact h.runs a' Q' hv
  stopped a' Q' p hv := by
    by_cases ha : a' = a
    · subst ha
      rw [show (T.thIns a' (Q, .running)).th.val a' = some (Q, .running) from
        FMap.val_insert_self _ _ _] at hv
      cases hv
    · rw [show (T.thIns a (Q, .running)).th.val a' = T.th.val a' from
        FMap.val_insert_of_ne _ ha _] at hv
      show (z.2.2.2.insert a ⟨Q⟩).val a' = _
      rw [FMap.val_insert_of_ne _ ha]
      exact h.stopped a' Q' p hv

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Agree.proof_thStop (h : T.Agree z) {a : 𝔸} {Q : Fml} {e : ThrE (Part 𝔸 W Fml)}
    (ha : T.th.val a = some (Q, e)) (pq : Part 𝔸 W Fml) :
    (T.thIns a (Q, .stopped pq)).Agree
      ((z.1, z.2.1, z.2.2.1, z.2.2.2.erase a) : Part 𝔸 W Fml) where
  hdls a' := by
    by_cases haa : a' = a
    · subst haa
      show z.2.1.val a' = _
      rw [h.hdls, ha]
      simp [Tbl.thIns]
    · show z.2.1.val a' = ((T.th.insert a (Q, .stopped pq)).val a').map _
      rw [FMap.val_insert_of_ne _ haa]
      exact h.hdls a'
  cells := h.cells
  runs a' Q' hv := by
    by_cases haa : a' = a
    · subst haa
      rw [show (T.thIns a' (Q, .stopped pq)).th.val a' = some (Q, .stopped pq) from
        FMap.val_insert_self _ _ _] at hv
      cases hv
    · rw [show (T.thIns a (Q, .stopped pq)).th.val a' = T.th.val a' from
        FMap.val_insert_of_ne _ haa _] at hv
      show (z.2.2.2.erase a).val a' = _
      rw [FMap.val_erase_of_ne _ haa]
      exact h.runs a' Q' hv
  stopped a' Q' p hv := by
    by_cases haa : a' = a
    · subst haa
      exact FMap.val_erase_self _ _
    · rw [show (T.thIns a (Q, .stopped pq)).th.val a' = T.th.val a' from
        FMap.val_insert_of_ne _ haa _] at hv
      show (z.2.2.2.erase a).val a' = _
      rw [FMap.val_erase_of_ne _ haa]
      exact h.stopped a' Q' p hv

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Agree.proof_thDel (h : T.Agree z) (a : 𝔸) :
    (T.thDel a).Agree ((z.1, z.2.1.erase a, z.2.2) : Part 𝔸 W Fml) where
  hdls a' := by
    by_cases ha : a' = a
    · subst ha
      simp [Tbl.thDel]
    · show (z.2.1.erase a).val a' = ((T.th.erase a).val a').map _
      rw [FMap.val_erase_of_ne _ ha, FMap.val_erase_of_ne _ ha]
      exact h.hdls a'
  cells := h.cells
  runs a' Q' hv := by
    by_cases ha : a' = a
    · subst ha
      rw [show (T.thDel a').th.val a' = none from FMap.val_erase_self _ _] at hv
      cases hv
    · rw [show (T.thDel a).th.val a' = T.th.val a' from FMap.val_erase_of_ne _ ha] at hv
      exact h.runs a' Q' hv
  stopped a' Q' p hv := by
    by_cases ha : a' = a
    · subst ha
      rw [show (T.thDel a').th.val a' = none from FMap.val_erase_self _ _] at hv
      cases hv
    · rw [show (T.thDel a).th.val a' = T.th.val a' from FMap.val_erase_of_ne _ ha] at hv
      exact h.stopped a' Q' p hv

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Agree.proof_lkIns (h : T.Agree z) (ℓ : 𝔸) (R : Fml) (e : LockE (Part 𝔸 W Fml)) :
    (T.lkIns ℓ (R, e)).Agree
      ((z.1, z.2.1, z.2.2.1.insert ℓ (LCell.full e.isHeld R), z.2.2.2) : Part 𝔸 W Fml) where
  hdls := h.hdls
  cells ℓ' := by
    by_cases hl : ℓ' = ℓ
    · subst hl
      simp [Tbl.lkIns]
    · show (z.2.2.1.insert ℓ _).val ℓ' = ((T.lk.insert ℓ (R, e)).val ℓ').map _
      rw [FMap.val_insert_of_ne _ hl, FMap.val_insert_of_ne _ hl]
      exact h.cells ℓ'
  runs := h.runs
  stopped := h.stopped

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Agree.proof_lkDel (h : T.Agree z) (ℓ : 𝔸) :
    (T.lkDel ℓ).Agree ((z.1, z.2.1, z.2.2.1.erase ℓ, z.2.2.2) : Part 𝔸 W Fml) where
  hdls := h.hdls
  cells ℓ' := by
    by_cases hl : ℓ' = ℓ
    · subst hl
      simp [Tbl.lkDel]
    · show (z.2.2.1.erase ℓ).val ℓ' = ((T.lk.erase ℓ).val ℓ').map _
      rw [FMap.val_erase_of_ne _ hl, FMap.val_erase_of_ne _ hl]
      exact h.cells ℓ'
  runs := h.runs
  stopped := h.stopped

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Agree.proof_runIns (h : T.Agree z) {a : 𝔸} (ha : T.th.val a = none) (Q : Fml) :
    T.Agree ((z.1, z.2.1, z.2.2.1, z.2.2.2.insert a ⟨Q⟩) : Part 𝔸 W Fml) where
  hdls := h.hdls
  cells := h.cells
  runs a' Q' hv := by
    have haa : a' ≠ a := fun e => by rw [e, ha] at hv; cases hv
    show (z.2.2.2.insert a ⟨Q⟩).val a' = _
    rw [FMap.val_insert_of_ne _ haa]
    exact h.runs a' Q' hv
  stopped a' Q' p hv := by
    have haa : a' ≠ a := fun e => by rw [e, ha] at hv; cases hv
    show (z.2.2.2.insert a ⟨Q⟩).val a' = _
    rw [FMap.val_insert_of_ne _ haa]
    exact h.stopped a' Q' p hv

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Agree.proof_runDel (h : T.Agree z) {a : 𝔸} (ha : ∀ Q, T.th.val a ≠ some (Q, .running)) :
    T.Agree ((z.1, z.2.1, z.2.2.1, z.2.2.2.erase a) : Part 𝔸 W Fml) where
  hdls := h.hdls
  cells := h.cells
  runs a' Q' hv := by
    have haa : a' ≠ a := fun e => ha Q' (e ▸ hv)
    show (z.2.2.2.erase a).val a' = _
    rw [FMap.val_erase_of_ne _ haa]
    exact h.runs a' Q' hv
  stopped a' Q' p hv := by
    by_cases haa : a' = a
    · subst haa
      exact FMap.val_erase_self _ _
    · show (z.2.2.2.erase a).val a' = _
      rw [FMap.val_erase_of_ne _ haa]
      exact h.stopped a' Q' p hv

theorem Good.proof_thIns (h : T.Good sem) (a : 𝔸) (e : Fml × ThrE (Part 𝔸 W Fml))
    (he : ∀ p, e.2 = .stopped p → p ∈ sem e.1) : (T.thIns a e).Good sem where
  free := h.free
  stopped a' Q p hv := by
    by_cases ha : a' = a
    · subst ha
      rw [show (T.thIns a' e).th.val a' = some e from FMap.val_insert_self _ _ _] at hv
      obtain rfl := Option.some.inj hv
      exact he p rfl
    · rw [show (T.thIns a e).th.val a' = T.th.val a' from FMap.val_insert_of_ne _ ha _] at hv
      exact h.stopped a' Q p hv
  precise := h.precise

theorem Good.proof_thDel (h : T.Good sem) (a : 𝔸) : (T.thDel a).Good sem where
  free := h.free
  stopped a' Q p hv := by
    by_cases ha : a' = a
    · subst ha
      rw [show (T.thDel a').th.val a' = none from FMap.val_erase_self _ _] at hv
      cases hv
    · rw [show (T.thDel a).th.val a' = T.th.val a' from FMap.val_erase_of_ne _ ha] at hv
      exact h.stopped a' Q p hv
  precise := h.precise

theorem Good.proof_lkIns (h : T.Good sem) (ℓ : 𝔸) (e : Fml × LockE (Part 𝔸 W Fml))
    (hp : Precise sem e.1) (he : ∀ r, e.2 = .free r → r ∈ sem e.1) : (T.lkIns ℓ e).Good sem where
  free ℓ' R r hv := by
    by_cases hl : ℓ' = ℓ
    · subst hl
      rw [show (T.lkIns ℓ' e).lk.val ℓ' = some e from FMap.val_insert_self _ _ _] at hv
      obtain rfl := Option.some.inj hv
      exact he r rfl
    · rw [show (T.lkIns ℓ e).lk.val ℓ' = T.lk.val ℓ' from FMap.val_insert_of_ne _ hl _] at hv
      exact h.free ℓ' R r hv
  stopped := h.stopped
  precise ℓ' e' hv := by
    by_cases hl : ℓ' = ℓ
    · subst hl
      rw [show (T.lkIns ℓ' e).lk.val ℓ' = some e from FMap.val_insert_self _ _ _] at hv
      obtain rfl := Option.some.inj hv
      exact hp
    · rw [show (T.lkIns ℓ e).lk.val ℓ' = T.lk.val ℓ' from FMap.val_insert_of_ne _ hl _] at hv
      exact h.precise ℓ' e' hv

theorem Good.proof_lkDel (h : T.Good sem) (ℓ : 𝔸) : (T.lkDel ℓ).Good sem where
  free ℓ' R r hv := by
    by_cases hl : ℓ' = ℓ
    · subst hl
      rw [show (T.lkDel ℓ').lk.val ℓ' = none from FMap.val_erase_self _ _] at hv
      cases hv
    · rw [show (T.lkDel ℓ).lk.val ℓ' = T.lk.val ℓ' from FMap.val_erase_of_ne _ hl] at hv
      exact h.free ℓ' R r hv
  stopped := h.stopped
  precise ℓ' e' hv := by
    by_cases hl : ℓ' = ℓ
    · subst hl
      rw [show (T.lkDel ℓ').lk.val ℓ' = none from FMap.val_erase_self _ _] at hv
      cases hv
    · rw [show (T.lkDel ℓ).lk.val ℓ' = T.lk.val ℓ' from FMap.val_erase_of_ne _ hl] at hv
      exact h.precise ℓ' e' hv

end Tbl

theorem TAct.proof_good {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hT : T.Good sem) : T'.Good sem := by
  cases h with
  | fork a Q ha hj => exact hT.proof_thIns a _ (fun p h => by simp at h)
  | stop a Q pq ha hpq hj =>
    exact hT.proof_thIns a _ (fun p h => by
      obtain rfl : pq = p := by simpa using h
      exact hpq)
  | join a Q pq hj ha hj' => exact hT.proof_thDel a
  | detach a Q e hj hQ ha he => exact hT.proof_thDel a
  | newlock ℓ R pR hP hl hpR hj hj' =>
    exact hT.proof_lkIns ℓ _ hP (fun r h => by
      obtain rfl : pR = r := by simpa using h
      exact hpR)
  | acquire ℓ cl r hh hj hl hj₁ hj' =>
    exact hT.proof_lkIns ℓ _ (show Precise sem cl.fml from hT.precise ℓ _ hl) (fun r h => by simp at h)
  | release ℓ cl pR hh hj hl hpR hj₀ hj' =>
    exact hT.proof_lkIns ℓ _ (show Precise sem cl.fml from hT.precise ℓ _ hl) (fun r h => by
      obtain rfl : pR = r := by simpa using h
      exact hpR)
  | destroy ℓ R r hj hl hj' => exact hT.proof_lkDel ℓ

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Lbl.proof_adj_plain {l : Lbl 𝔸 W Fml} (hl : l.plain) (z : Part 𝔸 W Fml) : l.adj z = z := by
  cases l <;> first | rfl | exact hl.elim

theorem TAct.proof_fitsAt {σ : Cfg 𝔸 S W Fml X} {g z p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml} {i : Slot 𝔸} (h : TAct sem σ.toTbl p l T' p') (hF : FitsAt sem σ g z)
    (hi : i ∈ σ.slots) (hie : ∀ a, i ≠ .ent a) (hil : ∀ ℓ, i ≠ .lock ℓ) (hp : σ.part g i = p) :
    ∃ z', BigJoin (Function.update ((σ.withTbl T').part g) i p') (σ.withTbl T').slots z' ∧
      T'.Agree (l.adj z') ∧ z'.2.2.2 = z.2.2.2 ∧ z'.1 = z.1 := by
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hi
  rw [hp] at hpE
  cases h with
  | fork a Q ha hj =>
    have hz : a ∉ z.2.1.dom := FMap.not_mem_dom_iff.2 (by rw [hF.agree.hdls, ha]; rfl)
    obtain ⟨x, hx, hxE⟩ := join_xchg hpE (join_hdl_of_not_mem Q hz)
    obtain rfl := join_func hj hx
    have hjs : Slot.ent a ∉ σ.slots := by
      rw [Cfg.ent_mem_slots]
      exact FMap.not_mem_dom_iff.2 ha
    refine ⟨((z.1, z.2.1.insert a ⟨Q⟩, z.2.2) : Part 𝔸 W Fml), ?_, hF.agree.proof_thIns a Q, rfl, rfl⟩
    rw [Cfg.part_thIns, Cfg.slots_thIns]
    exact BigJoin.add2 hi hjs hE (join_comm (join_emp E)) hxE
  | stop a Q pq ha hpq hj =>
    have hjs : Slot.ent a ∈ σ.slots := Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some ha)
    obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨(hie a).symm, hjs⟩)
    rw [Cfg.part_ent_of ha] at hje
    obtain rfl : E = e := join_func hje (join_comm (join_emp e))
    obtain ⟨E', hE', hp'⟩ := join_assoc (join_comm hj) hpE
    refine ⟨z, ?_, hF.agree.proof_thStop ha _, rfl, rfl⟩
    rw [Cfg.part_thIns, Cfg.slots_thIns, Finset.insert_eq_of_mem hjs]
    exact BigJoin.keep2 hi hjs (hie a) he hE' hp'
  | join a Q pq hj ha hj' =>
    have hjs : Slot.ent a ∈ σ.slots := Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some ha)
    obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨(hie a).symm, hjs⟩)
    rw [Cfg.part_ent_of ha] at hje
    have hz : z.2.1.val a = some ⟨Q⟩ := by rw [hF.agree.hdls, ha]; rfl
    obtain ⟨y, hy, hyh⟩ := join_xchg hj hpE
    obtain rfl : y = _ := join_cancel hyh (join_hdl_erase hz)
    obtain ⟨x, hx, hxe⟩ := join_assoc' hy hje
    obtain rfl := join_func hj' hx
    refine ⟨_, ?_, hF.agree.proof_thDel a, rfl, rfl⟩
    rw [Cfg.part_thDel, Cfg.slots_thDel]
    exact BigJoin.del2 emp hi (hie a) he hxe
  | detach a Q e₀ hj hQ ha he₀ =>
    have hjs : Slot.ent a ∈ σ.slots := Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some ha)
    obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨(hie a).symm, hjs⟩)
    rw [Cfg.part_ent_of ha, show ((Q, e₀) : Fml × ThrE (Part 𝔸 W Fml)).2.part = emp from he₀]
      at hje
    obtain rfl : E = e := join_func hje (join_comm (join_emp e))
    have hz : z.2.1.val a = some ⟨Q⟩ := by rw [hF.agree.hdls, ha]; rfl
    obtain ⟨y, hy, hyh⟩ := join_xchg hj hpE
    obtain rfl : y = _ := join_cancel hyh (join_hdl_erase hz)
    refine ⟨_, ?_, hF.agree.proof_thDel a, rfl, rfl⟩
    rw [Cfg.part_thDel, Cfg.slots_thDel]
    exact BigJoin.del2 emp hi (hie a) he hy
  | newlock ℓ R pR hP hl hpR hj hj' =>
    have hz : ℓ ∉ z.2.2.1.dom := FMap.not_mem_dom_iff.2 (by rw [hF.agree.cells, hl]; rfl)
    have hjs : Slot.lock ℓ ∉ σ.slots := by
      rw [Cfg.lock_mem_slots]
      exact FMap.not_mem_dom_iff.2 hl
    obtain ⟨E', hE', hp₀⟩ := join_assoc (join_comm hj) hpE
    obtain ⟨x, hx, hxE⟩ := join_xchg hp₀ (join_cell_of_not_mem (LCell.full false R) hz)
    obtain rfl := join_func hj' hx
    refine ⟨_, ?_, hF.agree.proof_lkIns ℓ R (.free pR), rfl, rfl⟩
    rw [Cfg.part_lkIns, Cfg.slots_lkIns]
    exact BigJoin.add2 hi hjs hE hE' hxE
  | acquire ℓ cl r hh hj hl hj₁ hj' =>
    have hjs : Slot.lock ℓ ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl)
    obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨(hil ℓ).symm, hjs⟩)
    rw [Cfg.part_lock_of hl] at hje
    have hz : z.2.2.1.val ℓ = some (LCell.full false cl.fml) := by
      rw [hF.agree.cells, hl]; rfl
    obtain ⟨x, hx, hxc⟩ := join_xchg hj hpE
    obtain ⟨y, hy, hyE⟩ := join_xchg hx (cell_flip hxc hz (Or.inr rfl) true)
    obtain rfl := join_func hj₁ hy
    obtain ⟨u, hu, hue⟩ := join_assoc' hyE hje
    obtain rfl := join_func hj' hu
    refine ⟨_, ?_, hF.agree.proof_lkIns ℓ cl.fml .held, rfl, rfl⟩
    rw [Cfg.part_lkIns, Cfg.slots_lkIns, Finset.insert_eq_of_mem hjs]
    exact BigJoin.keep2 hi hjs (hil ℓ) he (join_comm (join_emp e)) hue
  | release ℓ cl pR hh hj hl hpR hj₀ hj' =>
    have hjs : Slot.lock ℓ ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl)
    obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨(hil ℓ).symm, hjs⟩)
    rw [Cfg.part_lock_of hl] at hje
    obtain rfl : E = e := join_func hje (join_comm (join_emp e))
    have hz : z.2.2.1.val ℓ = some (LCell.full true cl.fml) := by
      rw [hF.agree.cells, hl]; rfl
    obtain ⟨x, hx, hxc⟩ := join_xchg hj hpE
    obtain ⟨E', hE', hp₁⟩ := join_assoc (join_comm hj₀) hx
    obtain ⟨y, hy, hyE⟩ := join_xchg hp₁ (cell_flip hxc hz (Or.inl hh) false)
    obtain rfl := join_func hj' hy
    refine ⟨_, ?_, hF.agree.proof_lkIns ℓ cl.fml (.free pR), rfl, rfl⟩
    rw [Cfg.part_lkIns, Cfg.slots_lkIns, Finset.insert_eq_of_mem hjs]
    exact BigJoin.keep2 hi hjs (hil ℓ) he hE' hyE
  | destroy ℓ R r hj hl hj' =>
    have hjs : Slot.lock ℓ ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl)
    obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨(hil ℓ).symm, hjs⟩)
    rw [Cfg.part_lock_of hl] at hje
    have hz : z.2.2.1.val ℓ = some (LCell.full false R) := by rw [hF.agree.cells, hl]; rfl
    obtain ⟨y, hy, hyc⟩ := join_xchg hj hpE
    obtain rfl : y = _ := join_cancel hyc (join_cell_erase hz)
    obtain ⟨x, hx, hxe⟩ := join_assoc' hy hje
    obtain rfl := join_func hj' hx
    refine ⟨_, ?_, hF.agree.proof_lkDel ℓ, rfl, rfl⟩
    rw [Cfg.part_lkDel, Cfg.slots_lkDel]
    exact BigJoin.del2 emp hi (hil ℓ) he hxe

theorem TAct.proof_fitsAt_thr_fst {σ : Cfg 𝔸 S W Fml X} {g z p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    (h : TAct sem σ.toTbl p l T' p') (hl : l.plain) (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (c, p)) (c' : Tree (thrSigF 𝔸 Fml S).R X) :
    ∃ z', FitsAt sem ((σ.withTbl T').setThr t c' p') g z' ∧ z'.1 = z.1 ∧ z'.2.2.2 = z.2.2.2 := by
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  obtain ⟨z', hz', hA, hzr, hz₁⟩ := h.proof_fitsAt hF (i := .thr t) (Cfg.thr_mem_slots.2 htm)
    (fun _ => by simp) (fun _ => by simp) (Cfg.part_thr_of ht)
  rw [Lbl.proof_adj_plain hl] at hA
  have htm' : Slot.thr t ∈ (σ.withTbl T').slots := Cfg.thr_mem_slots.2 htm
  refine ⟨z', ⟨?_, hA, h.proof_good hF.good, ?_⟩, hz₁, hzr⟩
  · rw [Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem htm']
    exact hz'
  · show Disjoint (σ.pool.insert t (c', p')).dom σ.out.dom
    rw [FMap.dom_insert, Finset.insert_eq_of_mem htm]
    exact hF.out

theorem TAct.proof_fitsAt_env {σ : Cfg 𝔸 S W Fml X} {g z g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml} (h : TAct sem σ.toTbl g l T' g') (hl : l.plain) (hF : FitsAt sem σ g z) :
    ∃ z', FitsAt sem (σ.withTbl T') g' z' := by
  obtain ⟨z', hz', hA, -⟩ := h.proof_fitsAt hF (i := .env) Cfg.env_mem_slots (fun _ => by simp)
    (fun _ => by simp) rfl
  rw [Lbl.proof_adj_plain hl] at hA
  refine ⟨z', ?_, hA, h.proof_good hF.good, hF.out⟩
  rw [Cfg.part_env (σ.withTbl T') g g']
  exact hz'

theorem Cfg.proof_bigJoin_dropTok {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} (t : 𝔸)
    (h : BigJoin (σ.part g) σ.slots z) :
    ∃ r, BigJoin ((σ.dropTok t).part g) (σ.dropTok t).slots r ∧ Join (σ.tokPart t) r z := by
  obtain ⟨r, hr, hj⟩ := h.take' (i := Slot.tok t) (fun hn =>
    Cfg.part_tok_none (FMap.not_mem_dom_iff.1 fun hm => hn (Cfg.tok_mem_slots.2 hm)))
  refine ⟨r, ?_, hj⟩
  rw [Cfg.part_dropTok, Cfg.slots_dropTok]
  exact hr.congr fun k hk => (Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _).symm

theorem proof_join_runTok_eq {a : 𝔸} {Q : Fml} {r z : Part 𝔸 W Fml} (h : Join (runTok W a Q) r z) :
    r = (z.1, z.2.1, z.2.2.1, z.2.2.2.erase a) :=
  join_cancel (join_comm h) (join_runTok_erase (runTok_sub ⟨r, join_comm h⟩))

theorem EAct.proof_tact_of_plain {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : EAct sem T g l T' g') (hl : l.plain) : TAct sem T g l T' g' := by
  cases h with
  | fork _ _ _ _ => exact hl.elim
  | stop _ _ _ _ _ _ => exact hl.elim
  | gone _ _ _ _ _ _ => exact hl.elim
  | node _ h => exact h

theorem EAct.proof_fork_fresh {σ : Cfg 𝔸 S W Fml X} {g g' z z₁ : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    {T' : Tbl 𝔸 W Fml} (h : EAct sem σ.toTbl g (.fork a Q) T' g') (hF : FitsAt sem σ g z)
    (hz₁ : BigJoin ((σ.withTbl T').part g') (σ.withTbl T').slots z₁) : a ∉ z.2.2.2.dom := by
  cases h with
  | fork _ _ hact hj =>
    rename_i x
    obtain ⟨z', hz', -, hzr, -⟩ := hact.proof_fitsAt hF (i := .env) Cfg.env_mem_slots
      (fun _ => by simp) (fun _ => by simp) rfl
    rw [← Cfg.part_env (σ.withTbl T') g x] at hz'
    obtain ⟨R, hR, hgR⟩ := hz₁.take Cfg.env_mem_slots
    have hR' : BigJoin ((σ.withTbl T').part x) ((σ.withTbl T').slots.erase .env) R :=
      hR.congr fun i hi => by
        rw [Cfg.part_env (σ.withTbl T') g' x, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    obtain ⟨R'', hR'', hxR⟩ := hz'.take Cfg.env_mem_slots
    obtain rfl := hR''.func hR'
    have hgR' : Join g' R'' z₁ := hgR
    have hxR' : Join x R'' z' := hxR
    obtain ⟨u, hu, hur⟩ := join_xchg hj hgR'
    obtain rfl := join_func hxR' hu
    rw [← hzr]
    exact FMap.not_mem_dom_iff.2 (not_mem_of_join_runTok hur)
  | node hl _ => exact hl.elim

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_fitsAt {σ σ' : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hF : FitsAt sem σ g z) :
    ∃ z', FitsAt sem σ' g z' ∧ ((∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p)) → z'.1 = z.1) ∧
      z'.2.2.2.dom ⊆ z.2.2.2.dom ∪ N := by
  cases h with
  | @base k v κ p e z₀ B b w' h' ht he hpe hact hj' =>
    have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
    have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
    obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
    rw [Cfg.part_thr_of ht] at hpE
    obtain rfl := he.func hE
    obtain rfl := join_func hpe hpE
    refine ⟨((w', z₀.2) : Part 𝔸 W Fml), ⟨?_,
      ⟨hF.agree.hdls, hF.agree.cells, hF.agree.runs, hF.agree.stopped⟩, hF.good, ?_⟩,
      fun hnb => absurd ht (hnb _ _ _ _), fun b hb => Finset.mem_union_left _ hb⟩
    · rw [Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hts]
      exact BigJoin.replace hts he ⟨hj', hpe.2⟩
    · show Disjoint (σ.pool.insert t _).dom σ.out.dom
      rw [FMap.dom_insert, Finset.insert_eq_of_mem htm]
      exact hF.out
  | @fork P Q κ p pc pp pp' z₀ a T' ht hP hpc hsplit hap hao hact hz₀ haz =>
    obtain rfl := hF.prod.func hz₀
    have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
    have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
    have has : Slot.thr a ∉ σ.slots := fun h => hap (Cfg.thr_mem_slots.1 h)
    have hta : t ≠ a := fun e => hap (e ▸ htm)
    obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
    rw [Cfg.part_thr_of ht] at hpE
    obtain ⟨E', hE', hpp⟩ := join_assoc (join_comm hsplit) hpE
    -- the child has its part, and the parent the other side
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
    -- the parent gets the handle
    obtain ⟨z', hz', hA, hzr, hzw⟩ := TAct.proof_fitsAt (σ := σ₁) hact hF₁ (i := .thr t)
      (Cfg.thr_mem_slots.2 htm₁)
      (fun _ => by simp) (fun _ => by simp) (Cfg.part_thr_of ht₁)
    have e := Cfg.setThr_setThr ((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl T') t
      (κ (Sum.inl a)) (κ (Sum.inl a)) pp pp'
    have htm' : Slot.thr t ∈ (σ₁.withTbl T').slots := Cfg.thr_mem_slots.2 htm₁
    have hz₁ : BigJoin (((σ₁.withTbl T').setThr t (κ (Sum.inl a)) pp').part g)
        ((σ₁.withTbl T').setThr t (κ (Sum.inl a)) pp').slots z' := by
      rw [Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem htm']
      exact hz'
    -- the child gets the run token
    have haz' : a ∉ z'.2.2.2.dom := by rw [hzr]; exact haz
    have hat : Slot.tok a ∉ ((σ₁.withTbl T').setThr t (κ (Sum.inl a)) pp').slots := fun hm => by
      have hm₀ := Cfg.tok_mem_slots.1 hm
      have hm' : a ∈ σ.tok.dom := hm₀
      obtain ⟨Q', hQ'⟩ := FMap.mem_dom_iff.1 hm'
      obtain ⟨r, -, hr⟩ := hF.prod.take (Cfg.tok_mem_slots.2 hm')
      rw [Cfg.part_tok_of hQ'] at hr
      exact haz (FMap.mem_dom_of_eq_some (runTok_sub ⟨r, join_comm hr⟩))
    refine ⟨_, ⟨?_, hA, hact.proof_good hF.good, ?_⟩, fun _ => hzw, ?_⟩
    · rw [Cfg.part_setTok, Cfg.slots_setTok, ← e]
      exact BigJoin.put hat hz₁ (join_comm (join_runTok_of_not_mem Q haz'))
    · show Disjoint ((σ.pool.insert a _).insert t _).dom σ.out.dom
      rw [FMap.dom_insert, FMap.dom_insert, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem htm)]
      exact Finset.disjoint_insert_left.2 ⟨hao, hF.out⟩
    · show (z'.2.2.2.insert a ⟨Q⟩).dom ⊆ _
      rw [FMap.dom_insert, hzr]
      intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ hb
  | @stop κ p Q ht htok hth hpQ =>
    have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
    have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
    have hact : TAct sem σ.toTbl p (.stop t p) (σ.toTbl.thIns t (Q, .stopped p)) emp :=
      .stop t Q p hth hpQ (join_emp p)
    obtain ⟨z', hz', hA, hzr, hzw⟩ := hact.proof_fitsAt hF (i := .thr t) hts (fun _ => by simp)
      (fun _ => by simp) (Cfg.part_thr_of ht)
    have hts' : Slot.thr t ∈ (σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))).slots :=
      Cfg.thr_mem_slots.2 htm
    have hz₁ : BigJoin (((σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))).dropThr t).part g)
        ((σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))).dropThr t).slots z' := by
      rw [Cfg.part_dropThr, Cfg.slots_dropThr]
      exact BigJoin.erase_emp hts' (Function.update_self _ _ _) hz'
    obtain ⟨r, hr, hjr⟩ := Cfg.proof_bigJoin_dropTok t hz₁
    rw [Cfg.tokPart_of (σ := (σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))).dropThr t) htok]
      at hjr
    obtain rfl := proof_join_runTok_eq hjr
    refine ⟨_, ⟨hr, hA, hact.proof_good hF.good, ?_⟩, fun _ => hzw, ?_⟩
    · show Disjoint (σ.pool.erase t).dom σ.out.dom
      rw [FMap.dom_erase]
      exact hF.out.mono_left (Finset.erase_subset _ _)
    · show (z'.2.2.2.erase t).dom ⊆ _
      rw [FMap.dom_erase, hzr]
      exact fun b hb => Finset.mem_union_left _ (Finset.mem_of_mem_erase hb)
  | @stopRest κ p r' Q ht htok hpQ hth hr =>
    have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
    have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
    obtain ⟨e, E, he, hje, -, hiE⟩ :=
      BigJoin.take2 (i := Slot.rest) (j := Slot.thr t) Cfg.rest_mem_slots hts (by simp) hF.prod
    rw [Cfg.part_thr_of ht] at hje
    obtain ⟨u, hu, hpu⟩ := join_assoc hje (join_comm hiE)
    obtain ⟨x, hx, hxe⟩ := join_assoc' hpu (join_comm hu)
    obtain rfl := join_func hr hx
    have hz₁ : BigJoin (((σ.dropThr t).setRest r').part g) ((σ.dropThr t).setRest r').slots z := by
      rw [Cfg.part_setRest, Cfg.slots_setRest, Cfg.part_dropThr, Cfg.slots_dropThr]
      exact BigJoin.del2 emp Cfg.rest_mem_slots (by simp) he hxe
    obtain ⟨r, hr', hjr⟩ := Cfg.proof_bigJoin_dropTok t hz₁
    rw [Cfg.tokPart_of (σ := (σ.dropThr t).setRest r') htok] at hjr
    obtain rfl := proof_join_runTok_eq hjr
    refine ⟨_, ⟨hr', hF.agree.proof_runDel (fun Q' h' => by rw [hth] at h'; cases h'), hF.good, ?_⟩,
      fun _ => rfl, ?_⟩
    · show Disjoint (σ.pool.erase t).dom σ.out.dom
      rw [FMap.dom_erase]
      exact hF.out.mono_left (Finset.erase_subset _ _)
    · show (z.2.2.2.erase t).dom ⊆ _
      rw [FMap.dom_erase]
      exact fun b hb => Finset.mem_union_left _ (Finset.mem_of_mem_erase hb)
  | @ret x p ht =>
    have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
    have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
    have hto : t ∉ σ.out.dom := Finset.disjoint_left.1 hF.out htm
    have hos : Slot.out t ∉ σ.slots := fun h => hto (Cfg.out_mem_slots.1 h)
    refine ⟨z, ⟨?_, hF.agree, hF.good, ?_⟩, fun _ => rfl, fun b hb => Finset.mem_union_left _ hb⟩
    · have hm := BigJoin.move hts hos hF.prod
      rw [Cfg.part_thr_of ht] at hm
      rw [Cfg.part_putOut, Cfg.slots_putOut, Cfg.part_dropThr, Cfg.slots_dropThr]
      exact hm
    · show Disjoint (σ.pool.erase t).dom (σ.out.insert t (x, p)).dom
      rw [FMap.dom_erase, FMap.dom_insert]
      refine Finset.disjoint_left.2 fun b hb hb' => ?_
      rcases Finset.mem_insert.1 hb' with rfl | hb'
      · exact Finset.notMem_erase _ _ hb
      · exact Finset.disjoint_left.1 hF.out (Finset.mem_of_mem_erase hb) hb'
  | join ht hact =>
    obtain ⟨z', hz', hzw, hzr⟩ := hact.proof_fitsAt_thr_fst trivial hF ht _
    exact ⟨z', hz', fun _ => hzw, fun b hb => Finset.mem_union_left _ (hzr ▸ hb)⟩
  | detach ht hact =>
    obtain ⟨z', hz', hzw, hzr⟩ := hact.proof_fitsAt_thr_fst trivial hF ht _
    exact ⟨z', hz', fun _ => hzw, fun b hb => Finset.mem_union_left _ (hzr ▸ hb)⟩
  | newlock ht hact =>
    obtain ⟨z', hz', hzw, hzr⟩ := hact.proof_fitsAt_thr_fst trivial hF ht _
    exact ⟨z', hz', fun _ => hzw, fun b hb => Finset.mem_union_left _ (hzr ▸ hb)⟩
  | acquire ht hact =>
    obtain ⟨z', hz', hzw, hzr⟩ := hact.proof_fitsAt_thr_fst trivial hF ht _
    exact ⟨z', hz', fun _ => hzw, fun b hb => Finset.mem_union_left _ (hzr ▸ hb)⟩
  | release ht hact =>
    obtain ⟨z', hz', hzw, hzr⟩ := hact.proof_fitsAt_thr_fst trivial hF ht _
    exact ⟨z', hz', fun _ => hzw, fun b hb => Finset.mem_union_left _ (hzr ▸ hb)⟩
  | destroy ht hact =>
    obtain ⟨z', hz', hzw, hzr⟩ := hact.proof_fitsAt_thr_fst trivial hF ht _
    exact ⟨z', hz', fun _ => hzw, fun b hb => Finset.mem_union_left _ (hzr ▸ hb)⟩

end Pool

end SSA
