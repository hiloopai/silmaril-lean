module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.Thms
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.ParentKey.Defs
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.Resolved.ParentKey.Order

public section

namespace Silmaril.SQLite.Relational.ForeignKey.Binding

open Silmaril.SQLite.Relational.Resolved (Language Table nameKey)

variable {n : Nat} {L : Language} {E : Type}

theorem keySlots_ordered (xs : List (Fin n)) (distinct : xs.Nodup) :
    keySlots xs xs = List.range xs.length :=
  Proofs.SQLite.Relational.ForeignKey.Binding.keySlots_ordered xs distinct

/-- Every slot occurs once and indexing by those slots recovers the key. -/
theorem keySlots_permutation {key wanted : List (Fin n)}
    (perm : key.Perm wanted) (distinct : wanted.Nodup) :
    (keySlots key wanted).Perm (List.range wanted.length) ∧
      (keySlots key wanted).map (fun j => wanted[j]?) = key.map some :=
  Proofs.SQLite.Relational.ForeignKey.Binding.keySlots_permutation perm distinct

theorem keySlots_scan (p : Table L) (pw : p.WF) (key wanted : List (Fin p.width))
    (requested : List String) (named : Named p wanted requested) :
    keySlots key wanted = key.map (fun i =>
      (requested.map nameKey).idxOf (nameKey (p.column i).name)) :=
  Proofs.SQLite.Relational.ForeignKey.Binding.keySlots_scan p pw key wanted requested named

variable (src : TableSchema Affinity E) (c p : Table L) (child : Key src.Index)
    (names : Option (Key String))

/-- Erasing the witness preserves every pair, its order, and every refusal. -/
theorem bindWithKey_erasure (cw : c.WF) (pw : p.WF) :
    (bindWithKey? src c p child names).map KeyBinding.pairs = bind? src c p child names :=
  Proofs.SQLite.Relational.ForeignKey.Binding.bindWithKey_erasure src c p child names cw pw

/-- The logical key is authorized and its slot mapping is a complete
permutation. This gives no priority among competing physical indexes. -/
theorem bindWithKey_sound (cw : c.WF) (pw : p.WF) {r : KeyBinding c p}
    (ok : bindWithKey? src c p child names = some r) : r.Valid names :=
  Proofs.SQLite.Relational.ForeignKey.Binding.bindWithKey_sound src c p child names cw pw ok

/-- Omission keeps the full primary terms, including collation overrides. -/
theorem bindWithKey_implicit (cw : c.WF) (pw : p.WF) {r : KeyBinding c p}
    (ok : bindWithKey? src c p child none = some r) :
    p.primaryKey? = some r.key ∧ r.pairs.map Prod.snd = r.key.columns ∧
      r.order = List.range r.pairs.length :=
  Proofs.SQLite.Relational.ForeignKey.Binding.bindWithKey_implicit src c p child cw pw ok

/-- For this witness, explicit lookup finds the first folded-name match. -/
theorem bindWithKey_scan (cw : c.WF) (pw : p.WF) (requested : Key String) {r : KeyBinding c p}
    (ok : bindWithKey? src c p child (some requested) = some r) :
    r.order = r.key.positions.columns.map (fun i =>
      (requested.columns.map nameKey).idxOf (nameKey (p.column i).name)) :=
  Proofs.SQLite.Relational.ForeignKey.Binding.bindWithKey_scan src c p child cw pw requested ok

theorem bindWithKey_repeated_names (cw : c.WF) (pw : p.WF) (requested : Key String)
    (repeatName : ¬ (requested.columns.map nameKey).Nodup) :
    bindWithKey? src c p child (some requested) = none :=
  Proofs.SQLite.Relational.ForeignKey.Binding.bindWithKey_repeated_names
    src c p child cw pw requested repeatName

end Silmaril.SQLite.Relational.ForeignKey.Binding
