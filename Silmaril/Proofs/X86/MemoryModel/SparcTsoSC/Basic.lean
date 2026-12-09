module

public import Silmaril.X86.MemoryModel.SparcTsoSC.Defs
public import Mathlib.Data.Fintype.EquivFin

/-!
# SC bridge for the SPARC TSO axioms: proofs

Proofs behind `Silmaril.X86.MemoryModel.SparcTsoSC.Thms`.

1. `execution_iff_readsLatest`: a finite trace has an SC heap execution
   (`Silmaril.Memory.SC.Step`) iff every load reads the latest earlier store.
2. `tsoConsistent_iff_readsLatest`: for an SC linearisation of a program order,
   the position order is TSO-consistent (Def. 2.3) from the total initial heap iff
   every load reads the latest earlier store. Axiom Vb is never the witness.
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC.Proofs

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.X86.MemoryModel.SparcTsoSC

universe u v w

variable {Tid : Type v} {Addr Val : Type u}

/-! ## SC executions read the latest store -/

section List

theorem latestIs_zero {es : List (Silmaril.Memory.Event Tid Addr Val)} {h : Addr → Val}
    {x : Addr} {v : Val} : LatestIs es h 0 x v ↔ h x = v := by
  simp [LatestIs]

theorem storeAt_cons_succ {e : Silmaril.Memory.Event Tid Addr Val} {es} {k : ℕ} {x : Addr} :
    StoreAt (e :: es) (k + 1) x ↔ StoreAt es k x := by
  simp [StoreAt]

/-- A head event that does not store to `x` is irrelevant to reads of `x`. -/
theorem latestIs_cons_other {e : Silmaril.Memory.Event Tid Addr Val} {es} {h h₁ : Addr → Val}
    {i : ℕ} {x : Addr} {v : Val} (he : ¬ ∃ t w, e = .store t x w) (hx : h₁ x = h x) :
    LatestIs (e :: es) h (i + 1) x v ↔ LatestIs es h₁ i x v := by
  have h0 : ¬ StoreAt (e :: es) 0 x := by
    rintro ⟨t, w, hw⟩; exact he ⟨t, w, by simpa using hw⟩
  unfold LatestIs
  rw [hx]
  constructor
  · rintro (⟨j, hj, ⟨t, hst⟩, hnone⟩ | ⟨hnone, hv⟩)
    · cases j with
      | zero => exact absurd ⟨t, v, hst⟩ h0
      | succ j =>
        refine .inl ⟨j, by omega, ⟨t, by simpa using hst⟩, fun k hk hki => ?_⟩
        rw [← storeAt_cons_succ (e := e)]; exact hnone (k + 1) (by omega) (by omega)
    · refine .inr ⟨fun j hj => ?_, hv⟩
      rw [← storeAt_cons_succ (e := e)]; exact hnone (j + 1) (by omega)
  · rintro (⟨j, hj, ⟨t, hst⟩, hnone⟩ | ⟨hnone, hv⟩)
    · refine .inl ⟨j + 1, by omega, ⟨t, by simpa using hst⟩, fun k hk hki => ?_⟩
      cases k with
      | zero => omega
      | succ k => rw [storeAt_cons_succ]; exact hnone k (by omega) (by omega)
    · refine .inr ⟨fun j hj => ?_, hv⟩
      cases j with
      | zero => exact h0
      | succ j => rw [storeAt_cons_succ]; exact hnone j (by omega)

/-- A head store to `x` determines reads of `x` that no later store shadows. -/
theorem latestIs_cons_store {es : List (Silmaril.Memory.Event Tid Addr Val)} {h h₁ : Addr → Val}
    {t : Tid} {i : ℕ} {x : Addr} {w v : Val} (hx : h₁ x = w) :
    LatestIs (.store t x w :: es) h (i + 1) x v ↔ LatestIs es h₁ i x v := by
  unfold LatestIs
  rw [hx]
  constructor
  · rintro (⟨j, hj, ⟨t', hst⟩, hnone⟩ | ⟨hnone, _⟩)
    · cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq,
          Silmaril.Memory.Event.store.injEq] at hst
        refine .inr ⟨fun j hj => ?_, hst.2.2⟩
        rw [← storeAt_cons_succ (e := .store t x w)]; exact hnone (j + 1) (by omega) (by omega)
      | succ j =>
        refine .inl ⟨j, by omega, ⟨t', by simpa using hst⟩, fun k hk hki => ?_⟩
        rw [← storeAt_cons_succ (e := .store t x w)]; exact hnone (k + 1) (by omega) (by omega)
    · exact absurd ⟨t, w, rfl⟩ (hnone 0 (by omega))
  · rintro (⟨j, hj, ⟨t', hst⟩, hnone⟩ | ⟨hnone, hv⟩)
    · refine .inl ⟨j + 1, by omega, ⟨t', by simpa using hst⟩, fun k hk hki => ?_⟩
      cases k with
      | zero => omega
      | succ k => rw [storeAt_cons_succ]; exact hnone k (by omega) (by omega)
    · refine .inl ⟨0, by omega, ⟨t, by simp [hv]⟩, fun k hk hki => ?_⟩
      cases k with
      | zero => omega
      | succ k => rw [storeAt_cons_succ]; exact hnone k (by omega)

theorem readsLatest_cons {e : Silmaril.Memory.Event Tid Addr Val} {es} {h h₁ : Addr → Val}
    (hother : ∀ x, (¬ ∃ t w, e = .store t x w) → h₁ x = h x)
    (hstore : ∀ t x w, e = .store t x w → h₁ x = w) :
    ReadsLatest (e :: es) h ↔ (∀ t x v, e = .load t x v → h x = v) ∧ ReadsLatest es h₁ := by
  have step : ∀ i x v, LatestIs (e :: es) h (i + 1) x v ↔ LatestIs es h₁ i x v := by
    intro i x v
    by_cases hs : ∃ t w, e = .store t x w
    · obtain ⟨t, w, rfl⟩ := hs; exact latestIs_cons_store (hstore t x w rfl)
    · exact latestIs_cons_other hs (hother x hs)
  constructor
  · intro hr
    refine ⟨fun t x v he => latestIs_zero.mp (hr 0 t x v (by simp [he])), fun i t x v hi => ?_⟩
    exact (step i x v).mp (hr (i + 1) t x v (by simpa using hi))
  · rintro ⟨h0, hr⟩ i t x v hi
    cases i with
    | zero => exact latestIs_zero.mpr (h0 t x v (by simpa using hi))
    | succ i => exact (step i x v).mpr (hr i t x v (by simpa using hi))

variable [DecidableEq Addr]

theorem execution_iff_readsLatest {h : Addr → Val} {es : List (Silmaril.Memory.Event Tid Addr Val)} :
    (∃ h', Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h') ↔ ReadsLatest es h := by
  induction es generalizing h with
  | nil => exact ⟨fun _ => fun i _ _ _ hi => by simp at hi, fun _ => ⟨h, .nil h⟩⟩
  | cons e es ih =>
    cases e with
    | load t x v =>
      rw [readsLatest_cons (h₁ := h) (fun _ _ => rfl) (by simp), ← ih]
      constructor
      · rintro ⟨h', hex⟩
        cases hex with | cons hs he => cases hs; exact ⟨by simp, _, he⟩
      · rintro ⟨hv, h', he⟩
        have : v = h x := (hv t x v rfl).symm
        subst this
        exact ⟨h', .cons (.load h t x) he⟩
    | store t x w =>
      rw [readsLatest_cons (h₁ := Function.update h x w)
        (fun y hy => Function.update_of_ne (fun hyx => hy ⟨t, w, by rw [hyx]⟩) _ _)
        (by rintro _ _ _ ⟨⟩; simp), ← ih]
      constructor
      · rintro ⟨h', hex⟩
        cases hex with | cons hs he => cases hs; exact ⟨by simp, _, he⟩
      · rintro ⟨-, h', he⟩
        exact ⟨h', .cons (.store h t x w) he⟩
    | fence t =>
      rw [readsLatest_cons (h₁ := h) (fun _ _ => rfl) (by simp), ← ih]
      constructor
      · rintro ⟨h', hex⟩
        cases hex with | cons hs he => cases hs; exact ⟨by simp, _, he⟩
      · rintro ⟨-, h', he⟩
        exact ⟨h', .cons (.fence h t) he⟩

/-- The final heap of an SC execution holds, at each location, the latest store's
value, or the initial value when the trace never stores there. -/
theorem latestIs_final {h h' : Addr → Val} {es : List (Silmaril.Memory.Event Tid Addr Val)}
    (he : Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h') (x : Addr) :
    LatestIs es h es.length x (h' x) := by
  induction he with
  | nil s => exact latestIs_zero.mpr rfl
  | @cons s s₁ _ e es hs _ ih =>
    show LatestIs (e :: es) s (es.length + 1) x _
    cases hs with
    | load => exact (latestIs_cons_other (by simp) rfl).mpr ih
    | fence => exact (latestIs_cons_other (by simp) rfl).mpr ih
    | store t y w =>
      by_cases hyx : y = x
      · subst hyx; exact (latestIs_cons_store (by simp)).mpr ih
      · exact (latestIs_cons_other (by simpa using hyx)
          (Function.update_of_ne (Ne.symm hyx) _ _)).mpr ih

end List

/-! ## Linearisations: TSO-consistency is reading the latest store -/

section Bridge

variable {P : Pomset.{w} (Act Addr Val)} {es : List (Silmaril.Memory.Event Tid Addr Val)}
  (L : SCLinearization P es)

theorem label_eq (a : P.E) : P.label a = eventAct es[(L.enum.symm a).val] := by
  simpa using L.label_enum (L.enum.symm a)

theorem order_of_lt {a b : P.E} (h : P.lt a b) : L.order a b := by
  have := L.extends_po (L.enum.symm a) (L.enum.symm b) (by simpa using h)
  exact this

theorem eventAct_isWriteTo {e : Silmaril.Memory.Event Tid Addr Val} {x : Addr} :
    (eventAct e).IsWriteTo x ↔ ∃ t w, e = .store t x w := by
  cases e <;> simp [eventAct, Act.IsWriteTo]

theorem eventAct_eq_write {e : Silmaril.Memory.Event Tid Addr Val} {x : Addr} {v : Val} :
    eventAct e = .write x v ↔ ∃ t, e = .store t x v := by
  cases e <;> simp [eventAct]

theorem eventAct_eq_read {e : Silmaril.Memory.Event Tid Addr Val} {x : Addr} {v : Val} :
    eventAct e = .read x v ↔ ∃ t, e = .load t x v := by
  cases e <;> simp [eventAct]

/-- The label of `a` writes `x` iff its trace position stores to `x`. -/
theorem isWriteTo_iff (a : P.E) (x : Addr) :
    (P.label a).IsWriteTo x ↔ StoreAt es (L.enum.symm a) x := by
  rw [label_eq L, eventAct_isWriteTo, StoreAt, List.getElem?_eq_getElem (L.enum.symm a).isLt]
  simp

theorem label_eq_write_iff (a : P.E) (x : Addr) (v : Val) :
    P.label a = .write x v ↔ ∃ t, es[(L.enum.symm a).val]? = some (.store t x v) := by
  rw [label_eq L, eventAct_eq_write, List.getElem?_eq_getElem (L.enum.symm a).isLt]
  simp

theorem label_eq_read_iff (a : P.E) (x : Addr) (v : Val) :
    P.label a = .read x v ↔ ∃ t, es[(L.enum.symm a).val]? = some (.load t x v) := by
  rw [label_eq L, eventAct_eq_read, List.getElem?_eq_getElem (L.enum.symm a).isLt]
  simp

/-- Position `k` names the event `L.enum ⟨k, _⟩`. -/
theorem pos_enum (k : ℕ) (hk : k < es.length) : (L.enum.symm (L.enum ⟨k, hk⟩)).val = k := by
  simp

theorem not_isWriteTo_of_read {a : P.E} {x y : Addr} {v : Val} (ha : P.label a = .read y v) :
    ¬ (P.label a).IsWriteTo x := by
  rw [ha]; exact id

theorem storeAt_lt {k : ℕ} {x : Addr} (hk : StoreAt es k x) : k < es.length := by
  obtain ⟨t, w, h⟩ := hk
  exact (List.getElem?_eq_some_iff.mp h).1

/-- Axiom Vb can never witness a read for an order extending `<_P`: the write would
have to be both before and after the read. This is where TSO's relaxed read rule
(reading one's own buffered write early) disappears under linearisation. -/
theorem not_axVb {T : P.E → P.E → Prop} (irrefl : ∀ a, ¬ T a a)
    (trans : ∀ {a b c}, T a b → T b c → T a c) (ext : ∀ a b, P.lt a b → T a b)
    {r : P.E} {x : Addr} {v : Val} (hr : P.label r = .read x v) : ¬ AxVb P T r x v := by
  rintro ⟨w, hw, hle, -, hrw⟩
  rcases hle with rfl | hlt
  · rw [hw] at hr; cases hr
  · exact irrefl _ (trans (ext _ _ hlt) hrw)

theorem readsLatest_of_tsoConsistent {h : Addr → Val}
    (hc : TsoConsistent P L.order (fun x => some (h x))) : ReadsLatest es h := by
  intro i t x v hi
  have hil : i < es.length := (List.getElem?_eq_some_iff.mp hi).1
  set r := L.enum ⟨i, hil⟩
  have hpr : (L.enum.symm r).val = i := pos_enum L i hil
  have hr : P.label r = .read x v := (label_eq_read_iff L r x v).mpr ⟨t, by rw [hpr]; exact hi⟩
  rcases hc.value r x v hr with ⟨w, hw, hwr, hmax, -⟩ | hb | ⟨hnone, -, hσ⟩
  · obtain ⟨t', hst⟩ := (label_eq_write_iff L w x v).mp hw
    have hwi : (L.enum.symm w).val < i := by
      rcases hwr with rfl | hlt
      · rw [hw] at hr; cases hr
      · rw [← hpr]; exact hlt
    refine .inl ⟨_, hwi, ⟨t', hst⟩, fun k hk hki hsk => ?_⟩
    have hkl := storeAt_lt hsk
    apply hmax (L.enum ⟨k, hkl⟩)
    · rw [isWriteTo_iff L, pos_enum L k hkl]; exact hsk
    · right; show (L.enum.symm _ : Fin _) < L.enum.symm r
      rw [Fin.lt_def, pos_enum L k hkl, hpr]; exact hki
    · show (L.enum.symm w : Fin _) < L.enum.symm _
      rw [Fin.lt_def, pos_enum L k hkl]; exact hk
  · exact absurd hb (not_axVb (T := L.order) (fun a => lt_irrefl (L.enum.symm a))
      (fun hab hbc => lt_trans hab hbc) (fun a b hab => order_of_lt L hab) hr)
  · refine .inr ⟨fun j hj hsj => ?_, Option.some.inj hσ⟩
    have hjl := storeAt_lt hsj
    apply hnone (L.enum ⟨j, hjl⟩)
    · rw [isWriteTo_iff L, pos_enum L j hjl]; exact hsj
    · right; show (L.enum.symm _ : Fin _) < L.enum.symm r
      rw [Fin.lt_def, pos_enum L j hjl, hpr]; exact hj

theorem tsoConsistent_of_readsLatest {h : Addr → Val} (hl : ReadsLatest es h) :
    TsoConsistent P L.order (fun x => some (h x)) where
  irrefl a := lt_irrefl (L.enum.symm a)
  trans hab hbc := lt_trans hab hbc
  ordering a b _ _ hne := by
    rcases lt_trichotomy (L.enum.symm a) (L.enum.symm b) with hlt | heq | hgt
    · exact .inl hlt
    · exact absurd (L.enum.symm.injective heq) hne
    · exact .inr hgt
  value r x v hr := by
    obtain ⟨t, hi⟩ := (label_eq_read_iff L r x v).mp hr
    set i := (L.enum.symm r).val with hi_def
    -- Events `T`-before `r` that write `x` sit at store positions before `i`.
    have before : ∀ w', (P.label w').IsWriteTo x → TLe P L.order w' r →
        (L.enum.symm w').val < i ∧ StoreAt es (L.enum.symm w') x := by
      intro w' hw' hle
      rcases hle with rfl | hlt
      · exact absurd hw' (not_isWriteTo_of_read hr)
      · exact ⟨hlt, (isWriteTo_iff L w' x).mp hw'⟩
    have tle_of_le : ∀ w', P.le w' r → TLe P L.order w' r := by
      rintro w' (rfl | hlt)
      · exact .inl rfl
      · exact .inr (order_of_lt L hlt)
    rcases hl i t x v hi with ⟨j, hj, ⟨t', hst⟩, hnone⟩ | ⟨hnone, hv⟩
    · have hjl : j < es.length := (List.getElem?_eq_some_iff.mp hst).1
      set w := L.enum ⟨j, hjl⟩
      have hpw : (L.enum.symm w).val = j := pos_enum L j hjl
      left
      refine ⟨w, (label_eq_write_iff L w x v).mpr ⟨t', by rw [hpw]; exact hst⟩,
        .inr (by show (L.enum.symm w : Fin _) < _; rw [Fin.lt_def, hpw]; exact hj),
        fun w' hw' hle hww' => ?_, fun w' hw' hle => ?_⟩
      · obtain ⟨hlt, hs⟩ := before w' hw' hle
        have : j < (L.enum.symm w').val := by rw [← hpw]; exact hww'
        exact hnone _ this hlt hs
      · obtain ⟨hlt, hs⟩ := before w' hw' (tle_of_le w' hle)
        rcases lt_trichotomy (L.enum.symm w').val j with hk | hk | hk
        · right; show (L.enum.symm w' : Fin _) < _; rw [Fin.lt_def, hpw]; exact hk
        · left; apply L.enum.symm.injective; apply Fin.ext; rw [hk, hpw]
        · exact absurd hs (hnone _ hk hlt)
    · right; right
      refine ⟨fun w' hw' hle => ?_, fun w' hw' hle => ?_, by simp [hv]⟩
      · obtain ⟨hlt, hs⟩ := before w' hw' hle
        exact hnone _ hlt hs
      · obtain ⟨hlt, hs⟩ := before w' hw' (tle_of_le w' hle)
        exact hnone _ hlt hs
  loadOp _ _ _ hlt := order_of_lt L hlt
  storeStore _ _ _ _ hlt := order_of_lt L hlt
  fork _ _ _ h₁ h₂ _ := ⟨order_of_lt L h₁, order_of_lt L h₂⟩
  join _ _ _ h₁ h₂ _ := ⟨order_of_lt L h₁, order_of_lt L h₂⟩

theorem tsoConsistent_iff_readsLatest {h : Addr → Val} :
    TsoConsistent P L.order (fun x => some (h x)) ↔ ReadsLatest es h :=
  ⟨readsLatest_of_tsoConsistent L, tsoConsistent_of_readsLatest L⟩

theorem programOrder (L : SCLinearization P es) : ProgramOrder P where
  po a := by rw [label_eq L]; cases es[(L.enum.symm a).val] <;> trivial
  finiteHeight b := Finite.of_injective (fun a : P.below b => L.enum.symm a.1)
    (fun a a' h => Subtype.ext (L.enum.symm.injective h))

/-- An SC linearisation is a linearisation in the sense of `Pomset.IsLinearization`. -/
theorem isLinearization (L : SCLinearization P es) : P.IsLinearization (es.map eventAct) := by
  refine ⟨(finCongr (List.length_map _)).trans L.enum, fun i => ?_, fun i j hij => ?_⟩
  · rw [Equiv.trans_apply, L.label_enum]; simp
  · have := L.extends_po _ _ hij
    rw [Fin.lt_def] at this ⊢; exact this

/-- Def. 2.3 is monotone in the initial state: defining more locations keeps every
order consistent. -/
theorem tsoConsistent_mono {T : P.E → P.E → Prop} {σ σ' : Addr → Option Val}
    (hc : TsoConsistent P T σ) (hσ : ∀ x v, σ x = some v → σ' x = some v) :
    TsoConsistent P T σ' :=
  { hc with
    value := fun r x v hr => (hc.value r x v hr).imp_right
      (Or.imp_right fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, hσ x v h₃⟩) }

end Bridge

end Silmaril.X86.MemoryModel.SparcTsoSC.Proofs
