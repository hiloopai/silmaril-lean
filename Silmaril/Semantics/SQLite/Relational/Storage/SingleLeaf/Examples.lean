module

import Silmaril.Semantics.SQLite.Relational.Storage.SingleLeaf.Thms

/-! Checked examples for the table-local composition seam. -/

namespace Silmaril.SQLite.Relational.Storage.SingleLeaf

open Silmaril.SQLite.Relational

private def sem : TableSemantics SqlValue Affinity Unit where
  evalGenerated _ _ := none
  evalCheck _ _ := some .true
  keyEqual _ _ first second := decide (first = second)
  foreignEqual _ _ first second := decide (first = second)

private abbrev Physical := Unit
private def baseRel : TableRel Physical sem := fun _ _ _ _ => True
private def pProfile : TableRel Physical sem := fun name _ _ _ => name = "p"
private def qProfile : TableRel Physical sem := fun name _ _ _ => name = "q"

/-- A two-name mixed profile: specialize table `p`, then independently
specialize table `q`, leaving all other names under the base relation. -/
private def mixedProfile : TableRel Physical sem :=
  specializeTable (specializeTable baseRel "p" pProfile) "q" qProfile

example (db : PackedDatabase ValueModel.sqlValue sem)
    (hp : ∀ schema table, db "p" = some ⟨schema, table⟩ →
      pProfile "p" () schema table)
    (hq : ∀ schema table, db "q" = some ⟨schema, table⟩ →
      qProfile "q" () schema table) :
    DatabaseTablesRel mixedProfile () db := by
  unfold mixedProfile
  apply DatabaseTablesRel.specialize
  · apply DatabaseTablesRel.specialize
    · intro name schema table present
      trivial
    · exact hp
  · exact hq

#check SingleLeafTable.toRowidTreeTable
#check PagePremises.ofWalkLeaf
#check RowidTreeTable.rowids_lt
#check SomeRowidTreeTable

end Silmaril.SQLite.Relational.Storage.SingleLeaf
