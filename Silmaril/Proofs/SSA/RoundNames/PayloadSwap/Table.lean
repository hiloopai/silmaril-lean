module

public import Silmaril.SSA.RoundNames.PayloadSwap.Defs
import Silmaril.Proofs.SSA.RoundNames.PayloadSwap.Support

namespace SSA.Pool.RoundNames.PayloadSwap.Proofs
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {w v : A} {Q : Std.Fml A} {p r : Payload A}
  {K : Finset (Slot A)} {T U : Table A} {i : Slot A} {a : A}

public theorem mem_sources : i ∈ sources w T ↔ ∃ Q r, Holds T i Q r ∧ w ∈ supp r := by
  classical
  rw [sources, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨_, _, hit, _⟩
  cases i with
  | lock a =>
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, FMap.mem_dom_of_eq_some hit, rfl⟩)
  | ent a =>
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, FMap.mem_dom_of_eq_some hit, rfl⟩)
  | _ => exact hit.elim

public theorem stored_iff : Stored w T ↔ (sources w T).Nonempty := by
  constructor
  · rintro (⟨a, h⟩ | ⟨a, h⟩)
    · exact ⟨.ent a, mem_sources.mpr h⟩
    · exact ⟨.lock a, mem_sources.mpr h⟩
  · rintro ⟨i, hi⟩
    obtain ⟨Q, r, here, hit⟩ := mem_sources.mp hi
    cases i with
    | ent a => exact Or.inl ⟨a, Q, r, here, hit⟩
    | lock a => exact Or.inr ⟨a, Q, r, here, hit⟩
    | _ => exact here.elim

public theorem holds_good (good : T.Good Std.Fml.sem) (held : Holds T i Q r) : r ∈ Q.sem := by
  cases i with
  | lock a => exact good.free _ _ _ held
  | ent a => exact good.stopped _ _ _ held
  | _ => exact held.elim

public theorem holds_table :
    Holds (table w v K T) i Q p ↔ ∃ r, Holds T i Q r ∧ atSlot w v K i r = p := by
  cases i with
  | lock a =>
    cases h : T.lk.val a with
    | none => simp [Holds, table, mapEntries, h]
    | some e => rcases e with ⟨R, _ | _⟩ <;> simp [Holds, table, mapEntries, h, -Prod.exists, and_assoc]
  | ent a =>
    cases h : T.th.val a with
    | none => simp [Holds, table, mapEntries, h]
    | some e => rcases e with ⟨R, _ | _⟩ <;> simp [Holds, table, mapEntries, h, -Prod.exists, and_assoc]
  | _ => simp [Holds]

public theorem sources_table (good : T.Good Std.Fml.sem) (ok : Eligible w v K T) :
    sources w (table w v K T) = sources w T \ K := by
  ext i
  rw [mem_sources, Finset.mem_sdiff, mem_sources]
  constructor
  · rintro ⟨Q, p, hit, mem⟩
    obtain ⟨r, here, rfl⟩ := holds_table.mp hit
    by_cases h : i ∈ K
    · rw [atSlot, ite_eq_left h] at mem
      exact ((replace_spec (holds_good good here) (ok i h Q r here)).2.2 mem).elim
    · rw [atSlot, ite_eq_right h] at mem
      exact ⟨⟨Q, r, here, mem⟩, h⟩
  · rintro ⟨⟨Q, p, here, mem⟩, off⟩
    exact ⟨Q, p, holds_table.mpr ⟨p, here, by rw [atSlot, ite_eq_right off]⟩, mem⟩

public theorem clear_iff (good : T.Good Std.Fml.sem) (ok : Eligible w v K T) :
    ¬ Stored w (table w v K T) ↔ sources w T ⊆ K := by
  rw [stored_iff, sources_table good ok, Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset]

private theorem slot_cases (good : T.Good Std.Fml.sem) (ok : Eligible w v K T) (here : Holds T i Q r) :
    atSlot w v K i r = r ∨
      i ∈ K ∧ w ∈ supp r ∧ SameLayout r (atSlot w v K i r) ∧ atSlot w v K i r ∈ Q.sem := by
  by_cases hi : i ∈ K
  · rw [atSlot, ite_eq_left hi]
    by_cases hw : w ∈ supp r
    · have spec := replace_spec (holds_good good here) (ok i hi Q r here)
      exact Or.inr ⟨hi, hw, spec.1, spec.2.1⟩
    · left; rw [replace, ite_eq_right hw]
  · left; rw [atSlot, ite_eq_right hi]

public theorem patch (good : T.Good Std.Fml.sem) (ok : Eligible w v K T) :
    Receipt.Patch Std.Fml.sem w K T (table w v K T) := by
  constructor
  · intro a
    cases h : T.lk.val a with
    | none => left; simp [table, mapEntries, h]
    | some e =>
      rcases e with ⟨Q, r | _⟩
      · have now := holds_table (w := w) (v := v) (K := K) (i := .lock a) |>.mpr ⟨r, h, rfl⟩
        rcases slot_cases (i := .lock a) good ok h with eq | changed
        · left; rwa [eq] at now
        · exact Or.inr ⟨Q, r, _, rfl, now, changed⟩
      · left; simp [table, mapEntries, h]
  · intro a
    cases h : T.th.val a with
    | none => left; simp [table, mapEntries, h]
    | some e =>
      rcases e with ⟨Q, _ | r⟩
      · left; simp [table, mapEntries, h]
      · have now := holds_table (w := w) (v := v) (K := K) (i := .ent a) |>.mpr ⟨r, h, rfl⟩
        rcases slot_cases (i := .ent a) good ok h with eq | changed
        · left; rwa [eq] at now
        · exact Or.inr ⟨Q, r, _, rfl, now, changed⟩

variable {D : Finset A}

public theorem eligible_fresh (flex : Flexible w T) (old : Supports (↑D : Set A) T) (fresh : v ∉ D) :
    Eligible w v K T := by
  intro i _ Q r here _
  refine ⟨flex i Q r here, fun mem => fresh ?_⟩
  cases i with
  | lock a => exact LockE.supp_of_free (Tbl.supports_lk old here).2.2 mem
  | ent a => exact ThrE.supp_of_stopped (Tbl.supports_th old here).2.2 mem
  | _ => exact here.elim

private theorem slot_bound (orig : supp r ⊆ D) (added : v ∈ D) : supp (atSlot w v K i r) ⊆ D := by
  unfold atSlot
  split
  · exact (replace_bound w v r).trans (Finset.insert_subset added orig)
  · exact orig

private theorem mapped {β : Type} [MulAction (FinPerm A) β] {m : FMap A β} {f : A → β → β}
    (old : Supports (↑D : Set A) m) (each : ∀ a b, m.val a = some b → Supports (↑D : Set A) (f a b)) :
    Supports (↑D : Set A) (mapEntries f m) := by
  intro π fix
  refine FMap.smul_eq_self (fun a ha => fix a (FMap.dom_subset_of_supports old ha)) ?_
  intro a b here
  change (m.val a).map _ = _ at here
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp here
  exact each a e he π fix

public theorem supported (old : Supports (↑D : Set A) T) (added : v ∈ D) :
    Supports (↑D : Set A) (table w v K T) := by
  obtain ⟨lk, th⟩ := Tbl.supports_iff.mp old
  apply Tbl.supports_iff.mpr
  constructor
  · apply mapped lk
    rintro a ⟨Q, r | _⟩ here
    · obtain ⟨_, hQ, hr⟩ := Tbl.supports_lk old here
      exact supports_pair (supports_iff_supp.mpr hQ)
        (LockE.supports_free (slot_bound (LockE.supp_of_free hr) added))
    · exact FMap.supports_val lk here
  · apply mapped th
    rintro a ⟨Q, _ | r⟩ here
    · exact FMap.supports_val th here
    · obtain ⟨_, hQ, hr⟩ := Tbl.supports_th old here
      exact supports_pair (supports_iff_supp.mpr hQ)
        (ThrE.supports_stopped (slot_bound (ThrE.supp_of_stopped hr) added))

private theorem must_edit (edit : Receipt.Patch Std.Fml.sem w K T U) (clear : ¬ Stored w U)
    (hold : Holds T i Q r) (mem : w ∈ supp r) : i ∈ K ∧ w ∉ supp Q := by
  cases i with
  | lock a =>
    rcases edit.locks a with same | ⟨_, _, s, was, now, site, _, _, sat⟩
    · exact (clear (Or.inr ⟨a, Q, r, same.trans hold, mem⟩)).elim
    · cases was.symm.trans hold
      exact ⟨site, fun h => clear (Or.inr ⟨a, Q, s, now, formula_support sat h⟩)⟩
  | ent a =>
    rcases edit.threads a with same | ⟨_, _, s, was, now, site, _, _, sat⟩
    · exact (clear (Or.inl ⟨a, Q, r, same.trans hold, mem⟩)).elim
    · cases was.symm.trans hold
      exact ⟨site, fun h => clear (Or.inl ⟨a, Q, s, now, formula_support sat h⟩)⟩
  | _ => exact hold.elim

public theorem clearable_iff (good : T.Good Std.Fml.sem) (old : Supports (↑D : Set A) T) :
    (∃ U, Receipt.Patch Std.Fml.sem w K T U ∧ ¬ Stored w U) ↔ sources w T ⊆ K ∧ Flexible w T := by
  constructor
  · rintro ⟨U, edit, clear⟩
    constructor
    · intro i hi
      obtain ⟨_, _, here, mem⟩ := mem_sources.mp hi
      exact (must_edit edit clear here mem).1
    · intro i Q r here mem
      exact (must_edit edit clear here (formula_support (holds_good good here) mem)).2 mem
  · rintro ⟨all, flex⟩
    obtain ⟨v, fresh⟩ := Infinite.exists_notMem_finset D
    have ok := eligible_fresh (K := K) flex old fresh
    exact ⟨table w v K T, patch good ok, (clear_iff good ok).mpr all⟩

end SSA.Pool.RoundNames.PayloadSwap.Proofs
