module

public import Silmaril.SSA.LocalDivergence.Relay.Machine.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Program.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Sem.Defs
import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms

/-! Relay pool steps in Neel Krishnaswami's calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section
namespace SSA.LocalDivergence.Relay.Proofs

open Nom Pool SepAlg
variable {X : Type} {σ σ' : Config X} {g p z : PartR} {t x : ℤ} {B N D : Finset ℤ}

/-! ## Exact effects of base steps -/

theorem blocked_inv (h : Step engine sem σ g t B N σ')
    (ht : σ.pool.val t = some (blocked, p)) : False := by
  obtain ⟨_, _, b, _⟩ := h.base_inv ht
  exact PEmpty.elim b

private theorem register_frame {e : PartR} (hj : Join p e z) (hw : p.1 ≠ none) :
    e.1 = none ∧ z.1 = p.1 := by
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hw
  have h : Join p.1 e.1 z.1 := hj.1
  rw [hm] at h ⊢
  exact join_register.mp h

theorem read_inv {f : Msg → Code X} {m : Msg} (h : Step engine sem σ g t B N σ')
    (ht : σ.pool.val t = some (readMsg f, p)) (hw : p.1 = some ⟨m⟩) :
    B = ∅ ∧ N = supp m ∧ σ' = σ.setThr t (f m) p := by
  obtain ⟨e, z, b, w', h', _, hj, ha, hj', hN, hσ⟩ := h.base_inv ht
  obtain ⟨hB, hb, rfl⟩ := actStep_read.mp ha
  have hz := (register_frame hj (by simp [hw])).2.trans hw
  have hm : b = m := congrArg Excl.val (Option.some.inj (hb.symm.trans hz))
  have hh : h' = p.1 := join_cancel hj' hj.1
  subst b
  change N = supp z.1 ∪ supp (m, z.1) at hN
  exact ⟨hB, by simpa [hz, supp_prod] using hN, by simpa [hh] using hσ⟩

theorem write_inv {m : Msg} {c : Code X} (h : Step engine sem σ g t B N σ')
    (ht : σ.pool.val t = some (writeMsg m c, p)) (hw : p.1 ≠ none) :
    B = ∅ ∧ N = supp p.1 ∪ supp m ∧ σ' = σ.setThr t c (some ⟨m⟩, p.2) := by
  obtain ⟨e, z, ⟨⟩, w', h', _, hj, ha, hj', hN, hσ⟩ := h.base_inv ht
  obtain ⟨hB, _, rfl⟩ := actStep_write.mp ha
  obtain ⟨he, hz⟩ := register_frame hj hw
  have hh : h' = some (Excl.mk m) :=
    join_cancel hj' (join_register.mpr ⟨he, rfl⟩)
  change N = supp z.1 ∪ supp ((), some (Excl.mk m)) at hN
  exact ⟨hB, by simpa [hz, supp_prod] using hN, by simpa [hh] using hσ⟩

private theorem pick_effect {f : ℤ × ℕ → Code X} (h : Step engine sem σ g t B N σ')
    (ht : σ.pool.val t = some (chooseKey f, p)) :
    ∃ z x n, BigJoin (σ.part g) σ.slots z ∧ B = {x} ∧ x ∉ supp z.1 ∧
      N = insert x (supp z.1) ∧ σ' = σ.setThr t (f (x, n)) p := by
  obtain ⟨e, z, ⟨x, n⟩, w', h', he, hj, ha, hj', hN, hσ⟩ := h.base_inv ht
  obtain ⟨hB, hx, rfl⟩ := actStep_pick.mp ha
  have hh : h' = p.1 := join_cancel hj' hj.1
  change N = supp z.1 ∪ supp ((x, n), z.1) at hN
  refine ⟨z, x, n, ?_, hB, hx, ?_, by simpa [hh] using hσ⟩
  · exact BigJoin.of_take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht)) he
      (by rw [Cfg.part_thr_of ht]; exact hj)
  · simpa [supp_prod, supp_name, Finset.union_insert] using hN

theorem chooseKey_inv {f : ℤ × ℕ → Code X} (h : Step engine sem σ g t B N σ')
    (ht : σ.pool.val t = some (chooseKey f, p)) :
    ∃ x n, B = {x} ∧ σ' = σ.setThr t (f (x, n)) p := by
  obtain ⟨_, x, n, _, hB, _, _, hσ⟩ := pick_effect h ht
  exact ⟨x, n, hB, hσ⟩

theorem chooseKey_at_inv {f : ℤ × ℕ → Code X} (hF : FitsAt sem σ g z)
    (h : Step engine sem σ g t B N σ') (ht : σ.pool.val t = some (chooseKey f, p)) :
    ∃ x n, B = {x} ∧ x ∉ supp z.1 ∧ N = insert x (supp z.1) ∧
      σ' = σ.setThr t (f (x, n)) p := by
  obtain ⟨z', x, n, hz', hk⟩ := pick_effect h ht
  rw [hz'.func hF.prod] at hk
  exact ⟨x, n, hk⟩

theorem step_chooseKey_at {f : ℤ × ℕ → Code X} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (chooseKey f, p)) (hx : x ∉ supp z.1) (n : ℕ) :
    Step engine sem σ g t {x} (insert x (supp z.1)) (σ.setThr t (f (x, n)) p) := by
  obtain ⟨e, he, hj⟩ := Cfg.take_thr hF.prod ht
  have ha := (actStep_pick (b := (x, n))).mpr ⟨rfl, hx, rfl⟩
  have h := Step.base (M := engine) (sem := sem) ht he hj ha hj.1
  change Step engine sem σ g t {x} (supp z.1 ∪ supp ((x, n), z.1)) _ at h
  simpa [supp_prod, supp_name, Finset.union_insert] using h

/-! ## Enabled steps of a good pool -/

variable [Nominal ℤ X]

theorem step_chooseKey {f : ℤ × ℕ → Code X} (hG : Good engine sem D σ g)
    (hs : Supports (↑D : Set ℤ) σ) (hg : supp g ⊆ D)
    (ht : σ.pool.val t = some (chooseKey f, p)) (hx : x ∉ D) (n : ℕ) :
    ∃ N, D ∪ N = insert x D ∧ Step engine sem σ g t {x} N (σ.setThr t (f (x, n)) p) := by
  obtain ⟨z, hF⟩ := hG.fits
  have hz := Cfg.supports_prod hs (supports_iff_supp.mpr hg) hF.prod
  have hw : supp z.1 ⊆ D := supp_subset fun π hπ => congrArg Prod.fst (hz π hπ)
  exact ⟨_, by rw [Finset.union_insert, Finset.union_eq_left.mpr hw],
    step_chooseKey_at hF ht (fun h => hx (hw h)) n⟩

theorem step_read {f : Msg → Code X} {m : Msg} (hG : Good engine sem D σ g)
    (ht : σ.pool.val t = some (readMsg f, p)) (hw : p.1 = some ⟨m⟩) :
    Step engine sem σ g t ∅ (supp m) (σ.setThr t (f m) p) := by
  obtain ⟨z, hF⟩ := hG.fits
  obtain ⟨e, he, hj⟩ := Cfg.take_thr hF.prod ht
  have hz := (register_frame hj (by simp [hw])).2.trans hw
  have ha := actStep_read.mpr ⟨rfl, hz, rfl⟩
  have h := Step.base (M := engine) (sem := sem) ht he hj ha hj.1
  change Step engine sem σ g t ∅ (supp z.1 ∪ supp (m, z.1)) _ at h
  simpa [hz, supp_prod] using h

theorem step_write {m : Msg} {c : Code X} (hG : Good engine sem D σ g)
    (ht : σ.pool.val t = some (writeMsg m c, p)) :
    Step engine sem σ g t ∅ (supp p.1 ∪ supp m) (σ.setThr t c (some ⟨m⟩, p.2)) := by
  obtain ⟨z, hF⟩ := hG.fits
  obtain ⟨e, he, hj⟩ := Cfg.take_thr hF.prod ht
  have hw := write_safe_iff.mp ((hG.safe _ _ _ ht).unfold.base .write m _ rfl _ _ (join_emp p.1)).1
  obtain ⟨hne, hz⟩ := register_frame hj hw
  have ha := (actStep_write (m := m)).mpr ⟨rfl, hz.symm ▸ hw, rfl⟩
  have hj' : Join (some (Excl.mk m)) e.1 (some (Excl.mk m)) := join_register.mpr ⟨hne, rfl⟩
  have h := Step.base (M := engine) (sem := sem) ht he hj ha hj'
  change Step engine sem σ g t ∅ (supp z.1 ∪ supp ((), some (Excl.mk m))) _ at h
  simpa [hz, supp_prod] using h

theorem step_acquire {ℓ : ℤ} {c : Code X} {R : Formula} {r : PartR}
    (hG : Good engine sem D σ g) (ht : σ.pool.val t = some (acquire ℓ c, p))
    (hl : σ.lk.val ℓ = some (R, .free r)) :
    ∃ p', TAct sem σ.toTbl p (.acquire ℓ r) (σ.toTbl.lkIns ℓ (R, .held)) p' ∧
      Step engine sem σ g t ∅ (supp r) ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .held))).setThr t c p') := by
  obtain ⟨z, hF⟩ := hG.fits
  obtain ⟨cl, p₀, hb, hj, _⟩ := (hG.safe _ _ _ ht).unfold.acquire ℓ _ rfl
  obtain ⟨rfl, _, p', _, _, ha⟩ := hF.acquire ht hb hj hl
  exact ⟨p', ha, Step.acquire ht ha⟩

theorem step_release {c : Code X} {R : Formula}
    (hG : Good engine sem D σ g) (ht : σ.pool.val t = some (release c, p))
    (hl : σ.lk.val wire = some (R, .held)) :
    ∃ r p', TAct sem σ.toTbl p (.release wire r) (σ.toTbl.lkIns wire (R, .free r)) p' ∧
      Step engine sem σ g t ∅ ∅ ((σ.withTbl (σ.toTbl.lkIns wire (R, .free r))).setThr t c p') := by
  obtain ⟨z, hF⟩ := hG.fits
  obtain ⟨cl, p₀, r, p₁, hb, hj, hr, hj₁, _⟩ := (hG.safe _ _ _ ht).unfold.release wire _ rfl
  obtain ⟨_, _, hp⟩ := Cfg.take_thr hF.prod ht
  have hsub := (Sub.of_join_right hj).trans (Sub.of_join_left hp)
  have hz : z.2.2.1.val wire = some (LCell.full true R) := by
    rw [hF.agree.cells, hl]
    rfl
  obtain ⟨rfl, _⟩ := cell_sub_full hsub hz
  -- Remove the deposited part before flipping the held share.
  obtain ⟨q, hq, _⟩ := join_assoc hj₁ hj
  obtain ⟨cq, hcq, _⟩ := cell_sub (Sub.of_join_right hq)
  have hbq := (cell_sub_fml (Sub.of_join_right hq) hcq).2 hb
  have hf := cell_flip_part hq hcq (hb.trans hbq.symm) false
  have ha := TAct.release (sem := sem) wire cl r hb hj hl hr hj₁ hf
  exact ⟨r, _, ha, Step.release ht ha⟩

/-- Every piece left by a split is supported by the names of the pool. -/
private theorem supports_residual {c : Code X} {r q : PartR}
    (hs : Supports (↑D : Set ℤ) σ) (ht : σ.pool.val t = some (c, p))
    (hj : Join r q p) : Supports (↑D : Set ℤ) q := by
  have hp := (Cfg.supports_thr hs ht).2.2
  rw [part_W1 w1 _ _ _ hj] at hp
  exact supports_iff_supp.mpr (Finset.subset_union_right.trans hp)

theorem step_newLock {R : Formula} {f : ℤ → Code X} (hG : Good engine sem D σ g)
    (hs : Supports (↑D : Set ℤ) σ) (ht : σ.pool.val t = some (newLock R f, p)) (hx : x ∉ D) :
    ∃ r p', TAct sem σ.toTbl p (.newlock x R r) (σ.toTbl.lkIns x (R, .free r)) p' ∧
      Step engine sem σ g t {x} {x}
        ((σ.withTbl (σ.toTbl.lkIns x (R, .free r))).setThr t (f x) p') := by
  obtain ⟨hR, r, q, hr, hj, _⟩ := (hG.safe _ _ _ ht).unfold.newlock R f rfl
  have hl : σ.lk.val x = none := by
    by_contra he
    exact hx (FMap.dom_subset_of_supports (Tbl.supports_iff.mp (Cfg.supports_tbl hs)).1
      ((σ.lk.hdom x).mpr he))
  have hq := supports_residual hs ht hj
  have hcell : Supports (↑D : Set ℤ) q.2.2.1 :=
    fun π hπ => congrArg (fun a : PartR => a.2.2.1) (hq π hπ)
  have hf := join_cell_of_not_mem (z := q) (LCell.full false R)
    (fun he => hx (FMap.dom_subset_of_supports hcell he))
  have ha := TAct.newlock x R r hR hl hr hj hf
  exact ⟨r, _, ha, Step.newlock ht ha⟩

theorem step_spawn {R : Formula} {child next : Code X} (hG : Good engine sem D σ g)
    (hs : Supports (↑D : Set ℤ) σ) (hg : supp g ⊆ D)
    (ht : σ.pool.val t = some (spawn R child next, p)) (hx : x ∉ D) :
    ∃ pc pp p', pc ∈ sem R ∧ Join pc pp p ∧
      TAct sem σ.toTbl pp (.fork x .done) (σ.toTbl.thIns x (.done, .running)) p' ∧
      Step engine sem σ g t {x} {x}
        ((((σ.setThr x child pc).withTbl (σ.toTbl.thIns x (.done, .running))).setThr t
          next p').setTok x .done) := by
  obtain ⟨z, hF⟩ := hG.fits
  obtain ⟨hR, pc, pp, hc, hj, _⟩ := (hG.safe _ _ _ ht).unfold.fork R .done _ rfl
  have ha : σ.th.val x = none := by
    by_contra he
    exact hx (FMap.dom_subset_of_supports (Tbl.supports_iff.mp (Cfg.supports_tbl hs)).2
      ((σ.th.hdom x).mpr he))
  have hp := supports_residual hs ht hj
  have hhdl : Supports (↑D : Set ℤ) pp.2.1 :=
    fun π hπ => congrArg (fun a : PartR => a.2.1) (hp π hπ)
  have hf := join_hdl_of_not_mem (z := pp) Formula.done
    (fun he => hx (FMap.dom_subset_of_supports hhdl he))
  have hact := TAct.fork (sem := sem) x .done ha hf
  have hz := Cfg.supports_prod hs (supports_iff_supp.mpr hg) hF.prod
  have hrun : Supports (↑D : Set ℤ) z.2.2.2 :=
    fun π hπ => congrArg (fun a : PartR => a.2.2.2) (hz π hπ)
  have hids := Cfg.ids_subset hs
  exact ⟨pc, pp, _, hc, hj, hact, Step.fork ht hR hc hj
    (fun he => hx (hids (Finset.mem_union_left _ he)))
    (fun he => hx (hids (Finset.mem_union_right _ he))) hact hF.prod
    (fun he => hx (FMap.dom_subset_of_supports hrun he))⟩

end SSA.LocalDivergence.Relay.Proofs
