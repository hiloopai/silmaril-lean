module

import Silmaril.SSA.RoundNames.PayloadSwap.Thms
import Silmaril.SSA.RoundNames.CachedName.Thms

/-! Remove the same name from a free lock and a stopped thread in an
actual execution on Neel Krishnaswami's standard SC heap. -/

open SSA SSA.Pool SSA.Nom SSA.Pool.RoundNames SSA.Pool.RoundNames.Receipt
open SSA.Pool.RoundNames.Receipt.Cache
open scoped Pointwise ProdAlg

private abbrev both : Finset (Slot Nat) := {.lock 1, .ent 0}
private noncomputable abbrev σ := stopped (.name 4)
private noncomputable abbrev changedTable := PayloadSwap.table 4 5 both σ.toTbl
private theorem lock : PayloadSwap.Holds σ.toTbl (.lock 1) invariant (cache (.name 4)) := rfl
private theorem ent : PayloadSwap.Holds σ.toTbl (.ent 0) result (output (.name 4)) := rfl

private theorem fit : Fits Std.Fml.sem σ frame := (publication (.name 4)).choose_spec.choose_spec.2
private theorem satL : cache (.name 4) ∈ invariant.sem := PayloadSwap.holds_good fit.choose_spec.good lock
private theorem satT : output (.name 4) ∈ result.sem := PayloadSwap.holds_good fit.choose_spec.good ent

private theorem okL : PayloadSwap.Admissible 4 5 invariant (cache (.name 4)) := by
  rw [PayloadSwap.Admissible, PayloadSwap.payload_support satL, PayloadSwap.formula_names]
  decide

private theorem okT : PayloadSwap.Admissible 4 5 result (output (.name 4)) := by
  rw [PayloadSwap.Admissible, PayloadSwap.payload_support satT, PayloadSwap.formula_names]
  decide

private theorem hitL : 4 ∈ supp (cache (.name 4)) := by
  rw [PayloadSwap.payload_support satL, PayloadSwap.formula_names]; decide

private theorem hitT : 4 ∈ supp (output (.name 4)) := by
  rw [PayloadSwap.payload_support satT, PayloadSwap.formula_names]; decide

private theorem eligible : PayloadSwap.Eligible 4 5 both σ.toTbl := by
  intro i hi Q r here
  simp only [both, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · cases lock.symm.trans here; exact okL
  · cases ent.symm.trans here; exact okT

private theorem exact_sources : PayloadSwap.sources 4 σ.toTbl = both := by
  ext i
  rw [PayloadSwap.mem_sources]
  constructor
  · rintro ⟨_, _, h, _⟩
    cases i with
    | lock a =>
      have ha := FMap.mem_dom_of_eq_some h
      change a ∈ ({1} : Finset Nat) at ha
      simpa [both] using ha
    | ent a =>
      have ha := FMap.mem_dom_of_eq_some h
      change a ∈ (insert 0 {0} : Finset Nat) at ha
      simpa [both] using ha
    | _ => exact h.elim
  · simp only [both, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact ⟨_, _, lock, hitL⟩
    · exact ⟨_, _, ent, hitT⟩

-- Both edited payloads store 5. The whole still fits with all tokens,
-- including the stopped thread's lock share, and the same outside handle.
private theorem mixed :
    ∃ l t z z', PayloadSwap.Holds changedTable (.lock 1) invariant l ∧ l.1.val 2 = some (.name 5) ∧
    PayloadSwap.Holds changedTable (.ent 0) result t ∧ t.1.val 3 = some (.name 5) ∧
    FitsAt Std.Fml.sem σ frame z ∧ FitsAt Std.Fml.sem (σ.withTbl changedTable) frame z' ∧
    SameLayout z z' ∧ ¬ Stored 4 changedTable := by
  obtain ⟨z, whole⟩ := fit
  obtain ⟨z', now, layout⟩ := (PayloadSwap.patch whole.good eligible).fits (g' := frame) ⟨rfl, rfl⟩ whole
  refine ⟨PayloadSwap.replace 4 5 (cache (.name 4)), PayloadSwap.replace 4 5 (output (.name 4)), z, z',
    PayloadSwap.holds_table.mpr ⟨_, lock, rfl⟩, ?_, PayloadSwap.holds_table.mpr ⟨_, ent, rfl⟩, ?_,
    whole, now, layout, (PayloadSwap.clear_iff whole.good eligible).mpr exact_sources.le⟩
  · rw [PayloadSwap.replace_val satL okL]; decide
  · rw [PayloadSwap.replace_val satT okT]; decide

-- A lock-only edit misses the stopped payload. An already clean cell
-- may hold the stand-in without being changed back to the secret.
private theorem clear_lock_only :
    Stored 4 (PayloadSwap.table 4 5 {.lock 1} σ.toTbl) := by
  have ok : PayloadSwap.Eligible 4 5 {.lock 1} σ.toTbl :=
    fun i hi => eligible i ((show ({.lock 1} : Finset (Slot Nat)) ⊆ both by decide) hi)
  rw [PayloadSwap.stored_iff, PayloadSwap.sources_table fit.choose_spec.good ok, exact_sources]
  decide

private theorem stand_in_untouched :
    PayloadSwap.replace 4 5 (cache (.name 5)) = cache (.name 5) := by
  have off : 4 ∉ supp (cache (.name 5)) := fun h => cleared (.inr ⟨1, invariant, _, rfl, h⟩)
  rw [PayloadSwap.replace, ite_eq_right off]

-- An invariant fixing the actual value prevents removal by *any*
-- same-layout alternative. Even ptAny fixes the address.
private def fixedValue : Formula := ⟨.pt 2 (.name 4), 0⟩

private theorem pinned_value :
    ¬ ∃ p : Resource, SameLayout (cache (.name 4)) p ∧ p ∈ fixedValue.sem ∧ 4 ∉ supp p := by
  have sat : cache (.name 4) ∈ fixedValue.sem := rfl
  rw [PayloadSwap.removable_iff sat, PayloadSwap.formula_names]
  decide

private theorem pinned_address :
    ¬ ∃ p : Resource, SameLayout (cache (.name 4)) p ∧ p ∈ invariant.sem ∧ 2 ∉ supp p := by
  rw [PayloadSwap.removable_iff satL, PayloadSwap.formula_names]
  decide

private theorem flex : PayloadSwap.Flexible 4 (Cache.table (.name 4)) := by
  intro i Q r h
  cases i with
  | lock a =>
    by_cases eq : a = 1 <;> simp [PayloadSwap.Holds, Cache.table, Tbl.lkIns, Tbl.thIns, Tbl.nil, eq] at h
    obtain ⟨rfl, _⟩ := h
    exact (okL hitL).1
  | ent a =>
    by_cases eq : a = 0 <;> simp [PayloadSwap.Holds, Cache.table, Tbl.lkIns, Tbl.thIns, Tbl.nil, eq] at h
  | _ => exact h.elim

private abbrev test := collect.test reserve
private noncomputable abbrev here := collect.atPos reserve 0

-- In contrast to lookup, publish already has 4 in its code. It still
-- publishes the exact same part after clearing the initial table.
-- The run need not satisfy any comparison with lookup.
private theorem replay_publication :
    ∃ v ∉ reserve, ∃ D U V word,
      ¬ Stored 4 U ∧
      PoolTraces.History.Along machine Std.Fml.sem test word
        (insert v reserve, (initial (.name 4) (publish (.name 4))).withTbl U, here)
        (D, σ.withTbl V, here) ∧
      (∀ e ∈ word, 4 ∉ deposited e.label) ∧ PayloadSwap.Holds V (.ent 0) result (output (.name 4)) := by
  have start := supported (v := .name 4) (by decide)
  have original := fits (.name 4) (publish (.name 4))
  obtain ⟨N, _, path, _⟩ := publication (.name 4)
  obtain ⟨v, _, fresh, lifted, second, _, edit, clear⟩ :=
    PayloadSwap.alternative start original path (Finset.Subset.refl _) flex ∅
  have added := Finset.subset_insert v reserve
  have bigger := start.mono added
  have tree := source_valid.sup.mono (Finset.coe_subset.mpr added)
  have safe := source_valid.runs test _ here 0 _ _ added bigger (fun _ => subset_rfl) original
  have pers := Designated.Ref.Model.mt_persAct (I := Designated.SC.Std.model Nat) Std.localActD16 Heap.w1
  obtain ⟨V, word, run, rel, _, _, noSend⟩ := Logged.replay (f := id) pers lifted edit ⟨rfl, rfl⟩
    (bigger.known tree) (second.known tree) original (fun y hy => (safe _ _ _ hy).nofault) (by simp)
    (no_receipt _ N 4)
  refine ⟨v, fresh, _, _, V, word, clear, run, noSend, ?_⟩
  rcases rel.threads 0 with same | ⟨_, _, _, _, _, bad, _⟩
  · exact same.trans ent
  · obtain ⟨Q, p, was, _⟩ := PayloadSwap.mem_sources.mp bad
    cases (show some (result, ThrE.running) = some (Q, ThrE.stopped p) from was)

-- The run from lookup does publish 4. The theorem now builds its own
-- alternative start. Since neither write nor stop is a take, the
-- receipt has to lie in the prelude, before publication.
private theorem receipt_before_write :
    ∃ ts, Logged machine Std.Fml.sem test [] ts
      (reserve, initial (.name 4) lookup, here) (reserve, initial (.name 4) (publish (.name 4)), here) ∧
    ∃ t ∈ ts, t.took Std.Fml.sem 4 ∧ 4 ∈ t.learnt := by
  have start := supported (v := .name 4) (by decide)
  obtain ⟨ts, pre⟩ := log (prelude (v := .name 4) (by decide) start.env start.state rfl)
  obtain ⟨N, _, post, _⟩ := publication (.name 4)
  have pers := Designated.Ref.Model.mt_persAct (I := Designated.SC.Std.model Nat) Std.localActD16 Heap.w1
  have gap : ¬ PayloadSwap.Holds (Cache.table (.name 4)) (.ent 0) result (output (.name 4)) := by
    intro e
    cases (show some (result, ThrE.running) = some (result, ThrE.stopped _) from e)
  have read : PayloadSwap.Readable σ.toTbl frame (.ent 0) := by change 0 ∈ ({0} : Finset Nat); decide
  obtain ⟨t, ht, took⟩ := PayloadSwap.publication_took pers Designated.SC.Std.mt_noInvent
    (LeR.refl target_valid) (Finset.Subset.refl _) (by decide) start (fits _ _) (fun _ => subset_rfl)
    (apart _) flex pre post (by simp) gap ent read hitT
  have earlier := (List.mem_append.mp ht).resolve_right (fun h => no_receipt _ N _ t h took)
  exact ⟨ts, pre, t, earlier, took, (Turn.received took).1⟩

-- The outside handle can collect the output. It supplies no reversible
-- route to edit the free lock whose whole share is inside that output.
private theorem missing_share :
    ¬ LockPath Std.Fml.sem 1 σ.toTbl frame := by
  rw [lockPath_iff fit]
  rintro ⟨b, hb, _⟩
  change b ∈ (∅ : Finset Nat) at hb
  simp at hb

-- Join the stopped thread. Put its output and key for lock 1 into
-- outer lock 6. The actor now holds only the share of 6. Both free
-- locks still contain 4 in distinct heap cells.
open SepAlg
local instance : SepAlg Resource := NomSepAlg.toSepAlg Nat

private noncomputable abbrev taken := σ.withTbl (σ.toTbl.thDel 0)
private noncomputable abbrev nested := taken.withTbl (taken.toTbl.lkIns 6 (result, .free (output (.name 4))))
private abbrev outerKey := cell (Heap Nat) 6 (LCell.full false result)
private abbrev locks : Finset Nat := {1, 6}
private noncomputable abbrev done := nested.withTbl (PayloadSwap.table 4 5 (locks.image Slot.lock) nested.toTbl)

private theorem nested_fit : Fits Std.Fml.sem nested outerKey := by
  have take : TAct Std.Fml.sem σ.toTbl frame (.join 0 (output (.name 4))) taken.toTbl (output (.name 4)) :=
    .join 0 result _ (join_comm (join_emp _)) ent (join_comm (join_emp _))
  have add : TAct Std.Fml.sem taken.toTbl (output (.name 4)) (.newlock 6 result (output (.name 4)))
      nested.toTbl outerKey := .newlock _ _ _ (Std.precise _) rfl satT (join_emp _) (join_comm (join_emp _))
  exact add.fitsAt_env trivial (take.fitsAt_env trivial fit.choose_spec).choose_spec

private theorem bounds : ∃ D : Finset Nat, 5 ∈ D ∧ Supports (↑D : Set Nat) nested ∧ supp outerKey ⊆ D := by
  obtain ⟨_, S, path, _⟩ := publication (.name 4)
  have start := supported (v := .name 4) (by decide)
  have h := Known.reach Heap.w1 (PoolTraces.History.reach_iff.mpr ⟨_, path.along⟩) (start.known source_valid.sup)
  let D := S ∪ insert 6 reserve
  have big : Supports (↑D : Set Nat) σ := h.pool.mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have ks := Cfg.supports_tbl big
  obtain ⟨at0, formula, stopped⟩ := Tbl.supports_th ks ent
  have newKey : 6 ∈ D := by simp [D]
  have entry := supports_pair (supports_iff_supp.mpr formula) (LockE.supports_free (ThrE.supp_of_stopped stopped))
  refine ⟨D, by simp [D, reserve], ?_, ?_⟩
  · exact Cfg.supports_withTbl (σ := σ) big (Tbl.supports_lkIns (Tbl.supports_thDel ks at0) newKey entry)
  · rw [outerKey, supp_cell]; exact Finset.insert_subset newKey formula

private theorem inner : PayloadSwap.Holds nested.toTbl (.lock 1) invariant (cache (.name 4)) := rfl
private theorem outer : PayloadSwap.Holds nested.toTbl (.lock 6) result (output (.name 4)) := rfl

private theorem routes : ∀ a ∈ locks, LockPath Std.Fml.sem a nested.toTbl outerKey ∧
    ∃ Q r, nested.lk.val a = some (Q, .free r) := by
  have share : 6 ∈ outerKey.2.2.1.dom := by decide
  have edge : Guards nested.toTbl 6 1 := ⟨_, _, outer, by decide⟩
  simp only [locks, Finset.mem_insert, Finset.mem_singleton]
  rintro a (rfl | rfl)
  · exact ⟨(lockPath_iff nested_fit).mpr ⟨6, share, .single edge⟩, _, _, inner⟩
  · exact ⟨.here share, _, _, outer⟩

private theorem nested_ok : PayloadSwap.Eligible 4 5 (locks.image Slot.lock) nested.toTbl := by
  intro i hi Q r h
  simp only [locks, Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · cases inner.symm.trans h; exact okL
  · cases outer.symm.trans h; exact okT

private theorem cover : PayloadSwap.sources 4 nested.toTbl ⊆ locks.image Slot.lock := by
  intro i hi
  obtain ⟨Q, r, here, _⟩ := PayloadSwap.mem_sources.mp hi
  cases i with
  | lock a =>
    have ha := FMap.mem_dom_of_eq_some here
    change a ∈ ({6, 1} : Finset Nat) at ha
    exact Finset.mem_image.mpr ⟨a, by simpa [locks, or_comm] using ha, rfl⟩
  | ent a =>
    have ha := FMap.mem_dom_of_eq_some here
    change a ∈ (insert 0 {0} : Finset Nat).erase 0 at ha
    simp at ha
  | _ => exact here.elim

private theorem nested_repairs :
    1 ∉ outerKey.2.2.1.dom ∧ Slot.lock 1 ∈ PayloadSwap.sources 4 nested.toTbl ∧
    Slot.lock 6 ∈ PayloadSwap.sources 4 nested.toTbl ∧ ¬ Stored 4 done.toTbl ∧
    ∃ D, Edits Std.Fml.sem {5} D nested outerKey done outerKey ∧ Fits Std.Fml.sem done outerKey := by
  obtain ⟨D, hv, ks, kg⟩ := bounds
  obtain ⟨moves, _, after⟩ := PayloadSwap.repair_locks nested_fit ks kg hv nested_ok routes
  exact ⟨by decide, PayloadSwap.mem_sources.mpr ⟨_, _, inner, hitL⟩, PayloadSwap.mem_sources.mpr ⟨_, _, outer, hitT⟩,
    (PayloadSwap.clear_iff nested_fit.choose_spec.good nested_ok).mpr cover, D, moves, after⟩

-- The observable cell can also be inside the *unchanged* inner lock.
-- Alter the guard's heap value, then reach the inner share through it.
private theorem edited_guard :
    Access Std.Fml.sem 4 (PayloadSwap.table 4 5 {.lock 6} nested.toTbl) outerKey := by
  have ok : PayloadSwap.Eligible 4 5 {.lock 6} nested.toTbl :=
    fun i hi => nested_ok i ((show ({.lock 6} : Finset (Slot Nat)) ⊆ locks.image Slot.lock by decide) hi)
  exact PayloadSwap.access nested_fit (PayloadSwap.patch nested_fit.choose_spec.good ok) ⟨rfl, rfl⟩
    inner (by simp) (routes 1 (by decide)).1 hitL
