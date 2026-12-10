module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Thms
meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.Scalar

/-! Small kernel-checked examples and executable fixtures for
`tools/sqlite-foreign-key/check.sh`. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey.Examples

open Silmaril.Relational.ForeignKey (Relation Edge changes)

def compound : Relation (Option Nat × Option Nat) (Option Nat × Option Nat) Bool where
  components := [false, true]
  childNull c second := (if second then c.2 else c.1).isNone
  parentNull p second := (if second then p.2 else p.1).isNone
  equal c p second := if second then c.2 == p.2 else c.1 == p.1

theorem partial_null_exempt : compound.ok [] (some 1, none) = true := by decide

theorem split_witness_rejected :
    compound.count [(some 1, some 2)] [(some 1, none), (none, some 2)] = 1 := by decide

def schema (coll : String) (parent : Bool) : TableSchema Affinity Unit where
  mode := .dynamic
  width := 2
  column i := {
    name := if i = 0 then "a" else "b"
    type := .dynamic (if !parent then none else if i = 0 then some "INTEGER" else some "TEXT")
      (if !parent then .blob else if i = 0 then .integer else .text)
    collation := if i = 1 then some coll else none }
  uniqueNames := by change Function.Injective (fun i : Fin 2 => if i = 0 then "a" else "b"); decide
  organization := .rowid none
  generation _ := none
  suppliedExists := ⟨0, rfl⟩
  inputsSupplied := by simp
  primaryKeySupplied := by simp
  organizationKey := trivial

def sem : TableSemantics SqlValue Affinity Unit where
  evalGenerated _ _ := none
  evalCheck _ _ := none
  keyEqual kind coll a b := compareChild kind coll a b == some true
  foreignEqual kind coll a b := compareChild kind coll a b == some true

def row (coll : String) (parent : Bool) (id : Int64) (a b : SqlValue) :
    TableRow ValueModel.sqlValue (schema coll parent) :=
  TableRow.ofCells id fun i => ⟨if i.val = 0 then a else b, rfl⟩

def fk : Declaration (schema "binary" false).Index :=
  ⟨⟨⟨0, by decide⟩, [⟨1, by decide⟩]⟩, "p", some ⟨"a", ["b"]⟩, {}⟩

def idx : IndexDecl Unit :=
  { table := "p", unique := true, columns := [{ term := .column "b" }, { term := .column "a" }] }

def aliasSchema : TableSchema Affinity Unit where
  mode := .strict
  width := 1
  column _ := { name := "id", type := .strict .integer }
  uniqueNames := by decide
  organization := .rowid (some 0)
  generation _ := none
  suppliedExists := ⟨0, rfl⟩
  inputsSupplied := by simp
  primaryKey := some ⟨0, []⟩
  primaryKeySupplied := by simp
  organizationKey := ⟨rfl, _, rfl, rfl⟩

def nameCases : List Bool :=
  let fk : Declaration Unit := { child := ⟨(), []⟩, parentTable := "p" }
  (resolve fk aliasSchema []).isSome ::
    ["id", "rowid", "_rowid_", "oid"].map fun name =>
      (resolve { fk with parentColumns := some ⟨name, []⟩ } aliasSchema []).isSome

def indexCases : List Bool :=
  let a : IndexColumn Unit := { term := .column "a" }
  let b : IndexColumn Unit := { term := .column "b", collation := some "binary" }
  [idx, { idx with unique := false }, { idx with predicate := some () },
    { idx with columns := [a] }, { idx with columns := [b, a] },
    { idx with columns := [{ term := .expression () }, a] }].map fun i =>
      (resolve fk (schema "nocase" true) [i]).isSome

def text (s : String) : SqlValue := .text (.utf8 s)

/-- One comparison grid per parent collation. NULL-bearing UNIQUE keys
occur twice. The UNIQUE index order is opposite to the FK order. -/
def sample (coll : String) (a b : SqlValue) : Option Nat := do
  let pairs ← resolve fk (schema coll true) [idx]
  let p := row coll true
  checkedCount sem pairs [row "binary" false 1 a b]
    [p 1 (.integer 7) (text "Ab"), p 2 (.integer 8) (text "9"),
     p 3 .null (text "Ab"), p 4 .null (text "Ab")]

def scalarCases : List (Option Nat) := do
  let coll ← ["binary", "nocase", "rtrim"]
  let a ← [SqlValue.null, .integer 7, text "0007", .integer 8, text "bad"]
  let b ← [SqlValue.null, text "Ab", text "aB", text "Ab ", text "9", .integer 9]
  return sample coll a b

#guard sample "nocase" (text "0007") (text "aB") == some 0
#guard sample "binary" (text "7.0") (text "Ab") == none
#guard sample "custom" (.integer 7) (text "Ab") == none

abbrev Rows := List (Option Nat) × List Nat

def single : Relation (Option Nat) Nat Unit :=
  ⟨[()], fun c _ => c.isNone, fun _ _ => false, fun c p _ => c == some p⟩

def singleEdge (deferred : Bool) : Edge Rows :=
  ⟨_, _, _, single, Prod.fst, Prod.snd, deferred⟩

def start : Connection Rows := { enabled := true, current := { db := ([some 7], [7]) } }

/-- A single changed parent and one referencing child. Default 9 has no
parent, so SET DEFAULT can itself produce an outstanding violation. -/
def writeParent (s : Connection Rows) (policy : Policy) (update : Bool) : Option (Connection Rows) := do
  let replacement := if update then some (some 8) else none
  let action ← actionFor single policy s.enabled s.force (some 7) 7 replacement true none (some 9)
  let children := match action with
    | .keep => [some 7]
    | .delete => []
    | .assign key => [key]
  let db := (children, if update then [8] else [])
  s.statement db (changes [singleEdge policy.deferred] s.current.db db)

theorem declared_restrict_early :
    (writeParent (start.save "outer") { deferred := true, onDelete := .restrict } false).isNone :=
  by decide

theorem forced_restrict_waits :
    (writeParent ((start.save "outer").deferForeignKeys true) { onDelete := .restrict } false).isSome :=
  by decide

/-- Record statement acceptance, child state (0 absent, 1 NULL), violation
count, nested and outer release, state after recovery and the force flag. -/
def actionCase (action : Action) (deferred force update : Bool) : List Nat :=
  let s := (((start.save "outer").save "inner").foreignKeys false).deferForeignKeys force
  let attempted := writeParent s ⟨deferred, action, action⟩ update
  let t := attempted.getD s
  let inner := t.release "inner"
  let u := inner.getD t
  let outer := u.release "outer"
  let recovered := outer.orElse fun _ => (u.rollbackTo "outer").bind (·.release "outer")
  let child (state : Connection Rows) := (state.current.db.1.head?.map (·.getD 1)).getD 0
  [s.enabled.toNat, attempted.isSome.toNat, child t, single.count t.current.db.1 t.current.db.2,
   inner.isSome.toNat, outer.isSome.toNat, recovered.isSome.toNat, child (recovered.getD u),
   (recovered.getD u).force.toNat]

def actionCases : List (List Nat) := do
  let action ← [Action.noAction, .restrict, .cascade, .setNull, .setDefault]
  let deferred ← [false, true]
  let force ← [false, true]
  let update ← [false, true]
  return actionCase action deferred force update

/-- Starting clean, then switching deferral off after an orphan was
inserted, can leave an invalid committed snapshot. -/
def resetTrace : Option Nat := do
  let s ← start.beginTx
  let d : Rows := ([some 7, some 8], [7])
  let t ← s.statement d (changes [singleEdge true] s.current.db d)
  guard t.commit.isNone
  let u ← (t.deferForeignKeys false).commit
  return single.count u.current.db.1 u.current.db.2

theorem reset_can_commit_orphan : resetTrace = some 1 := by decide

/-- Child writes induced by ON DELETE CASCADE on a self-referencing table. -/
abbrev Tree := List (Nat × Option Nat)

def cascadeDelete (rows : Tree) (id : Nat) : Option (Tree × List Nat) :=
  let kept := rows.filter fun row => row.1 != id
  let affected := kept.filter fun row => single.references row.2 id
  some (kept, affected.map Prod.fst)

def chain : Tree := [(1, none), (2, some 1), (3, some 2)]

theorem recursive_delete : runEdits cascadeDelete 3 chain 1 = some [] := by decide
theorem shallow_delete_rejected : runEdits cascadeDelete 1 chain 1 = none := by decide

end Silmaril.SQLite.Relational.ForeignKey.Examples
