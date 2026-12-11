module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.ParentKey.Defs
import Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.Thms

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey.Binding

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.Resolved (Language Table nameKey Ordered)
open Silmaril.SQLite.Relational.ForeignKey.Binding

variable {n : Nat} {L : Language} {E : Type}

theorem keySlots_ordered (xs : List (Fin n)) (distinct : xs.Nodup) :
    keySlots xs xs = List.range xs.length := by
  unfold keySlots
  apply List.ext_getElem (by simp)
  intro i h h'
  simpa only [List.getElem_map, List.getElem_range] using
    distinct.idxOf_getElem i (by simpa using h)

theorem keySlots_permutation {key wanted : List (Fin n)}
    (perm : key.Perm wanted) (distinct : wanted.Nodup) :
    (keySlots key wanted).Perm (List.range wanted.length) ∧
      (keySlots key wanted).map (fun j => wanted[j]?) = key.map some := by
  constructor
  · rw [← keySlots_ordered _ distinct]
    exact perm.map _
  · rw [keySlots, List.map_map]
    apply List.map_congr_left
    intro x hx
    exact List.getElem?_idxOf (perm.mem_iff.mp hx)

private theorem witness_of_target {p : Table L} {names : Option (Key String)}
    {ts : List (Ordered (Fin p.width))} (target : ParentTarget p names ts) :
    ∃ k, KeyBinding.witness? p names ts = some k ∧ KeyBinding.IsWitness p names ts k ∧
      k.positions.columns.Perm (ts.map (·.value)) := by
  cases names with
  | none =>
    obtain ⟨k, hk, rfl⟩ := target
    exact ⟨k, hk, ⟨hk, rfl⟩, .refl _⟩
  | some names =>
    obtain ⟨ids, _, ⟨k, hk, perm, coll⟩, terms⟩ := target
    have map : ts.map (·.value) = ids := by rw [← terms]; simp [Function.comp_def]
    have elig : eligible p k (ts.map (·.value)) = true := by
      simp only [eligible, map, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
      exact ⟨perm, coll⟩
    have ok : (KeyBinding.witness? p (some names) ts).isSome := List.find?_isSome.mpr ⟨k, hk, elig⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp ok
    have h := List.find?_some hj
    exact ⟨j, hj, ⟨List.mem_of_find?_eq_some hj, h⟩, of_decide_eq_true (Bool.and_eq_true_iff.mp h).1⟩

variable (src : TableSchema Affinity E) (c p : Table L) (child : Key src.Index)
    (names : Option (Key String))

private theorem of_bind (cw : c.WF) (pw : p.WF) {pairs : List (Pair c p)}
    (ok : bind? src c p child names = some pairs) :
    ∃ r, bindWithKey? src c p child names = some r ∧ r.pairs = pairs ∧
      KeyBinding.IsWitness p names (r.pairs.map Prod.snd) r.key ∧ r.parentPositions.Nodup ∧
      r.key.positions.columns.Perm r.parentPositions := by
  obtain ⟨ids, terms, _, target, len, nodup, eq⟩ := (bind_iff src c p cw pw child names _).mp ok
  have right : pairs.map Prod.snd = terms := by rw [← eq, List.map_snd_zip len.ge]
  obtain ⟨k, hk, allowed, perm⟩ := witness_of_target target
  refine ⟨⟨pairs, k⟩, ?_, rfl, ?_⟩
  · simp [bindWithKey?, ok, right, hk]
  · simpa only [KeyBinding.parentPositions, right] using And.intro allowed (And.intro nodup perm)

theorem bindWithKey_erasure (cw : c.WF) (pw : p.WF) :
    (bindWithKey? src c p child names).map KeyBinding.pairs = bind? src c p child names := by
  cases ok : bind? src c p child names with
  | none => simp [bindWithKey?, ok]
  | some pairs =>
    obtain ⟨r, got, same, _⟩ := of_bind src c p child names cw pw ok
    simp [got, same]

theorem bindWithKey_sound (cw : c.WF) (pw : p.WF) {r : KeyBinding c p}
    (ok : bindWithKey? src c p child names = some r) :
    r.Valid names := by
  have legacy : bind? src c p child names = some r.pairs := by
    rw [← bindWithKey_erasure src c p child names cw pw, ok]; rfl
  obtain ⟨t, ht, _, auth, nodup, perm⟩ := of_bind src c p child names cw pw legacy
  have := Option.some.inj (ht.symm.trans ok)
  subst t
  have len : r.parentPositions.length = r.pairs.length := by simp [KeyBinding.parentPositions]
  obtain ⟨bij, read⟩ := keySlots_permutation perm nodup
  refine ⟨auth, perm.nodup_iff.mpr nodup, len ▸ bij, read, ?_⟩
  intro eq
  rw [KeyBinding.order, eq, keySlots_ordered _ nodup, len]

theorem bindWithKey_implicit (cw : c.WF) (pw : p.WF) {r : KeyBinding c p}
    (ok : bindWithKey? src c p child none = some r) :
    p.primaryKey? = some r.key ∧ r.pairs.map Prod.snd = r.key.columns ∧
      r.order = List.range r.pairs.length := by
  have h := bindWithKey_sound src c p child none cw pw ok
  obtain ⟨pk, terms⟩ := h.witness
  exact ⟨pk, terms, h.ordered (by unfold KeyBinding.parentPositions; rw [terms]; rfl)⟩

/-- First match by folded column name is first match by resolved position. -/
theorem keySlots_scan (pw : p.WF) (key wanted : List (Fin p.width)) (requested : List String)
    (named : Named p wanted requested) :
    keySlots key wanted = key.map (fun i =>
      (requested.map nameKey).idxOf (nameKey (p.column i).name)) := by
  rw [← named]
  unfold keySlots
  apply List.map_congr_left
  intro i _
  clear named
  induction wanted with
  | nil => simp
  | cons j js ih =>
    by_cases eq : j = i
    · subst j
      simp
    · have ne : nameKey (p.column j).name ≠ nameKey (p.column i).name :=
        fun h => eq (pw.names h)
      simp only [List.map_cons, List.idxOf_cons_ne _ eq, List.idxOf_cons_ne _ ne, ih]

private theorem explicit_named (cw : c.WF) (pw : p.WF) (requested : Key String)
    {r : KeyBinding c p} (ok : bindWithKey? src c p child (some requested) = some r) :
    Named p r.parentPositions requested.columns ∧ r.parentPositions.Nodup := by
  have legacy : bind? src c p child (some requested) = some r.pairs := by
    rw [← bindWithKey_erasure src c p child (some requested) cw pw, ok]; rfl
  obtain ⟨ids, terms, _, ⟨wanted, named, _, ht⟩, len, distinct, eq⟩ :=
    (bind_iff src c p cw pw child (some requested) _).mp legacy
  rw [KeyBinding.parentPositions, ← eq, List.map_snd_zip len.ge]
  refine ⟨?_, distinct⟩
  rw [← ht]
  simpa [Function.comp_def] using named

theorem bindWithKey_scan (cw : c.WF) (pw : p.WF) (requested : Key String) {r : KeyBinding c p}
    (ok : bindWithKey? src c p child (some requested) = some r) :
    r.order = r.key.positions.columns.map (fun i =>
      (requested.columns.map nameKey).idxOf (nameKey (p.column i).name)) := by
  exact keySlots_scan p pw _ _ _ (explicit_named src c p child cw pw requested ok).1

theorem bindWithKey_repeated_names (cw : c.WF) (pw : p.WF) (requested : Key String)
    (repeatName : ¬ (requested.columns.map nameKey).Nodup) :
    bindWithKey? src c p child (some requested) = none := by
  cases ok : bindWithKey? src c p child (some requested) with
  | none => rfl
  | some r =>
    obtain ⟨named, distinct⟩ := explicit_named src c p child cw pw requested ok
    rw [← named] at repeatName
    exact (repeatName (distinct.map pw.names)).elim

end Silmaril.Proofs.SQLite.Relational.ForeignKey.Binding
