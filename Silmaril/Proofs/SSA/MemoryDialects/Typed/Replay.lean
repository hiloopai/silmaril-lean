module

public import Silmaril.SSA.MemoryDialects.Typed.Defs

public section
namespace Silmaril.Proofs.SSA.MemoryDialects.Typed

open _root_.SSA _root_.SSA.Nom
open Silmaril.SSA.MemoryDialects Silmaril.SSA.MemoryDialects.Typed

variable {X : Type} [Nominal Nat X] {σ σ' : State X} {h h' : Store}
  {aux : Nat → Bool} {s s' : World Slot} {e : Event Slot} {es : List (Event Slot)}

private theorem decode_put (a : Nat) (v : Slot) :
    decode aux (s.put a v) = Function.update (decode aux s) a (if aux a then none else v) := by
  funext x
  by_cases eq : x = a <;> simp [decode, World.put, eq]

private theorem ordinary {a : Nat} (eq : h.val = decode aux s) (ha : a ∈ h.dom) :
    aux a = false := by
  have hv := (h.hdom a).mp ha
  cases hx : aux a
  · rfl
  · simp [eq, decode, hx] at hv

private theorem decode_set {a : Nat} {v : Value} (eq : h.val = decode aux s)
    (ha : aux a = false) : (h.set a v).val = decode aux (s.put a (some v)) := by
  rw [decode_put, ← eq, ha]
  funext x
  by_cases hx : x = a <;> simp [SSA.Heap.set_val, hx]

private theorem write_effect {x y : Slot} {c : Option Slot}
    (he : (Access.write x).effect c = some y) : x = y := by
  cases c <;> simp_all [Access.effect]

private theorem read_effect {x y : Slot} {c : Option Slot}
    (he : (Access.read x).effect c = some y) : c = some x ∧ y = x := by
  cases c <;> simp_all [Access.effect]

private theorem act_read {a : Nat} {v : Value} (hv : h.val a = some v) :
    I.M.ActStep ⟨.inl .read, a⟩ h ∅ v h := by
  refine ⟨{Res.mk ∅ (v, h)}, ?_, rfl, Finset.empty_subset _, disjoint_bot_left⟩
  change (h.val a).map _ = _
  rw [hv]
  rfl

private theorem act_write {a : Nat} {v : Value} (hv : a ∈ h.dom) :
    I.M.ActStep ⟨.inl .write, (a, v)⟩ h ∅ PUnit.unit (h.set a v) := by
  refine ⟨{Res.mk ∅ (PUnit.unit, h.set a v)}, ?_, rfl, Finset.empty_subset _, disjoint_bot_left⟩
  change (if a ∈ h.dom then _ else none) = _
  rw [ite_eq_left hv]
  rfl

private theorem act_free {a : Nat} (hv : a ∈ h.dom) :
    I.M.ActStep ⟨.inl .free, a⟩ h ∅ PUnit.unit (h.erase a) := by
  refine ⟨{Res.mk ∅ (PUnit.unit, h.erase a)}, ?_, rfl, Finset.empty_subset _, disjoint_bot_left⟩
  change (if a ∈ h.dom then _ else none) = _
  rw [ite_eq_left hv]
  rfl

private theorem act_alloc {a : Nat} {v : Value} (hh : a ∉ supp h) (hv : a ∉ supp (𝔸 := Nat) v) :
    I.M.ActStep ⟨.inl .alloc, v⟩ h {a} a (h.set a v) := by
  refine ⟨_, rfl, ⟨a, hh, hv, rfl⟩, ?_, Finset.disjoint_singleton_left.mpr hh⟩
  change {a} ⊆ supp (𝔸 := Nat) (a, h.set a v)
  rw [supp_prod, supp_name]
  exact Finset.subset_union_left

private theorem act_choice (b : PUnit ⊕ PUnit) :
    I.M.ActStep ⟨.inl .ch, PUnit.unit⟩ h ∅ b h := by
  refine ⟨_, rfl, ?_, Finset.empty_subset _, disjoint_bot_left⟩
  cases b with
  | inl => exact Or.inl rfl
  | inr => exact Or.inr rfl

private theorem sync_decode {t op} (step : SCStep s (.sync t op) s') :
    decode aux s' = decode aux s := by
  cases step
  rfl

theorem reflect (issue : Issue aux σ h e σ' h') (eq : h.val = decode aux s)
    (step : SCStep s e s') (safe : ¬ I.M.PoolFault σ h) :
    Genuine e ∧ h'.val = decode aux s' ∧
      (I.M.PoolStep σ h (made e) σ' h' ∨ (σ' = σ ∧ h' = h ∧ made e = ∅)) := by
  cases issue with
  | @read i a r κ ht =>
    have mapped : h.val a ≠ none := by
      intro hn
      apply safe (.base ht ?_)
      change (h.val a).map _ = none
      rw [hn]
      rfl
    have ha := ordinary eq ((h.hdom a).mpr mapped)
    cases step with
    | cell _ _ he =>
      obtain ⟨hc, hw⟩ := read_effect he
      rw [hw]
      have hr : h.val a = r := by simp [eq, decode, ha, hc]
      cases r with
      | none => exact (mapped hr).elim
      | some v =>
        refine ⟨Option.some_ne_none _, ?_, .inl (.base ht (act_read hr) disjoint_bot_left)⟩
        rw [decode_put, ← eq, ha]
        simp [← hr]
  | @write i a v κ ht =>
    have mapped : a ∈ h.dom := by
      by_contra hn
      apply safe (.base ht ?_)
      change (if a ∈ h.dom then _ else none) = none
      exact ite_eq_right hn
    cases step with
    | cell _ _ he =>
      rw [← write_effect he]
      exact ⟨trivial, decode_set eq (ordinary eq mapped),
        .inl (.base ht (act_write mapped) disjoint_bot_left)⟩
  | @free i a κ ht =>
    have mapped : a ∈ h.dom := by
      by_contra hn
      apply safe (.base ht ?_)
      change (if a ∈ h.dom then _ else none) = none
      exact ite_eq_right hn
    cases step with
    | cell _ _ he =>
      rw [← write_effect he]
      refine ⟨trivial, ?_, .inl (.base ht (act_free mapped) disjoint_bot_left)⟩
      rw [decode_put, ← eq, ordinary eq mapped]
      funext x
      by_cases hx : x = a <;> simp [SSA.Heap.erase, hx]
  | @alloc i a v κ ht ha hf hh hv =>
    cases step with
    | @cell _ _ _ w _ _ he =>
      have hw : some v = w := by cases hx : s.heap a <;> simp_all [Access.effect]
      rw [← hw]
      exact ⟨trivial, decode_set eq ha,
        .inl (.base ht (act_alloc hh hv) (Finset.disjoint_singleton_left.mpr hf))⟩
  | @cas t a x y ok ha =>
    cases step
    refine ⟨trivial, ?_, .inr ⟨rfl, rfl, rfl⟩⟩
    have hv : decode aux s a = none := by simp [decode, ha]
    rw [decode_put, ha]
    simp [← hv, eq]
  | choice ht => exact ⟨trivial, eq.trans (sync_decode step).symm,
      .inl (.base ht (act_choice _) disjoint_bot_left)⟩
  | finish _ _ => exact ⟨trivial, eq.trans (sync_decode step).symm, .inr ⟨rfl, rfl, rfl⟩⟩
  | fork ht hf hh => exact ⟨trivial, eq.trans (sync_decode step).symm, .inl (.fork ht hf hh)⟩
  | join ht hj => exact ⟨trivial, eq.trans (sync_decode step).symm, .inl (.join ht hj)⟩
  | detach ht hj => exact ⟨trivial, eq.trans (sync_decode step).symm, .inl (.detach ht hj)⟩
  | newLock ht hf hh => exact ⟨trivial, eq.trans (sync_decode step).symm, .inl (.newlock ht hf hh)⟩
  | acquire ht hf => exact ⟨trivial, eq.trans (sync_decode step).symm, .inl (.acquire ht hf)⟩
  | release ht hf => exact ⟨trivial, eq.trans (sync_decode step).symm, .inl (.release ht hf)⟩
  | destroy ht hf => exact ⟨trivial, eq.trans (sync_decode step).symm, .inl (.destroy ht hf)⟩

theorem replay (log : Schedule aux σ h es σ' h') (eq : h.val = decode aux s)
    (path : (sc Slot).Path s es s') (safe : ¬ I.M.PoolFaults σ h) :
    h'.val = decode aux s' ∧ (∀ e ∈ es, Genuine e) ∧ I.M.PoolReaches σ h σ' h' ∧
      ∀ x, σ'.Done x → I.M.PoolExits σ h (privateNames es) x h' := by
  induction log generalizing s with
  | nil =>
    cases path with
    | silent bad _ => exact bad.elim
    | nil => exact ⟨eq, by simp, .refl _ _, fun _ done => .done done⟩
  | cons issue log ih =>
    cases path with
    | silent bad _ => exact bad.elim
    | visible st rest =>
      obtain ⟨nr, eq', mv⟩ := reflect issue eq st (fun bad => safe ⟨_, _, .refl _ _, bad⟩)
      rcases mv with mv | ⟨rfl, rfl, hn⟩
      · obtain ⟨eqF, ok, reaches, exits⟩ := ih eq' rest (by
          rintro ⟨_, _, more, bad⟩
          exact safe ⟨_, _, .step mv more, bad⟩)
        exact ⟨eqF, List.forall_mem_cons.mpr ⟨nr, ok⟩, .step mv reaches,
          fun x done => .step mv (exits x done)⟩
      · obtain ⟨eqF, ok, reaches, exits⟩ := ih eq' rest safe
        rw [privateNames, hn, Finset.empty_union]
        exact ⟨eqF, List.forall_mem_cons.mpr ⟨nr, ok⟩, reaches, exits⟩

end Silmaril.Proofs.SSA.MemoryDialects.Typed
