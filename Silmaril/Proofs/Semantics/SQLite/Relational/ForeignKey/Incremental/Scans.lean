module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Incremental.Defs

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.Relational.ForeignKey (Relation Exclusive Edge)

variable {V A E DB Op : Type} {model : ValueModel V A} {sem : TableSemantics V A E}
variable {child parent : TableSchema A E}

theorem exclusive_of_unique (pairs : List (child.Index × parent.Index))
    (key : Key parent.Index) (covered : ∀ i ∈ key.columns, ∃ j, (j, i) ∈ pairs)
    (coherent : Coherent model sem parent key)
    (cs : List (TableRow model child)) (ps : List (TableRow model parent)) (p : TableRow model parent)
    (unique : ∀ q ∈ ps, parent.keyConflict model sem key p q = false) :
    Exclusive (relation model sem pairs) cs ps p := by
  intro c _ ref q hq
  cases w : (relation model sem pairs).witness c q
  · rfl
  have conflict : parent.keyConflict model sem key p q = true := by
    simp [Relation.references, Relation.witness, relation] at ref w
    simp only [TableSchema.keyConflict, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    intro i hi
    obtain ⟨j, hj⟩ := covered i hi
    have cn := ref.1 j i hj
    obtain ⟨pn, ep⟩ := ref.2 j i hj
    obtain ⟨qn, eq⟩ := w j i hj
    exact ⟨⟨pn, qn⟩, coherent i hi _ _ _ cn pn qn ep eq⟩
  rw [unique q hq] at conflict
  contradiction

theorem exclusive_of_valid (pairs : List (child.Index × parent.Index))
    (key : Key parent.Index) (covered : ∀ i ∈ key.columns, ∃ j, (j, i) ∈ pairs)
    (declared : parent.primaryKey = some key ∨ key ∈ parent.uniqueKeys)
    (coherent : Coherent model sem parent key)
    (cs : List (TableRow model child)) (ps : List (TableRow model parent)) (p : TableRow model parent)
    (valid : parent.TableValid model sem (p :: ps)) :
    Exclusive (relation model sem pairs) cs ps p := by
  apply exclusive_of_unique pairs key covered coherent
  intro q hq
  have distinct := (List.pairwise_cons.mp valid.2).1 q hq
  simp [TableSchema.distinctRows] at distinct
  rcases declared with pk | uk
  · simpa [pk] using distinct.1.2
  · exact distinct.2 key uk

theorem localWrites_refine {edges : List (Edge DB)}
    {editor : Bool → Bool → DB → Op → Option (DB × List Op)} {depth : Nat}
    {s t : Connection DB} (h : LocalWrites edges editor depth s t) :
    Writes edges editor depth s t := by
  induction h with
  | nil => exact .nil _
  | step _ on edited plan accepted ih =>
    rw [plan.events_eq] at accepted
    exact .step ih on ⟨_, edited, accepted⟩

end Silmaril.Proofs.SQLite.Relational.ForeignKey
