module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Defs
public import Silmaril.Semantics.SQLite.Relational.Schema.SqlValue
public import Silmaril.Semantics.SQLite.Relational.SelectWhere.Thms

/-! Bounded comparison for child-to-parent lookups. An unsupported comparison
is distinct from an unequal pair. The parent is already stored. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey

def parentAffinity {m : TypingMode} : DeclaredColumnType Affinity m → Affinity
  | .dynamic _ a => a
  | .dynamicAny => .numeric
  | .strict t => t.affinity

/-- NOCASE folds ASCII A-Z only. RTRIM removes trailing ASCII spaces only.
Exclude embedded NULs and non-UTF-8 here. -/
def collationBytes (name : String) (t : Text) : Option (List UInt8) := do
  guard (t.encoding == .utf8 && (String.fromUTF8? t.bytes).isSome)
  let bs := t.bytes.data.toList
  guard (!bs.contains 0)
  match name with
  | "nocase" => some (bs.map fun b => if 65 ≤ b && b ≤ 90 then b + 32 else b)
  | "rtrim" => some ((bs.reverse.dropWhile (· == 32)).reverse)
  | _ => none

/-- Comparison affinity, without STRICT write rejection. This slice excludes
REAL values and REAL affinity, and propagates unsupported numeric syntax. -/
def compareChild {m : TypingMode} (kind : DeclaredColumnType Affinity m)
    (collation : Option String) (child parent : SqlValue) : Option Bool := do
  let aff := parentAffinity kind
  let coll := (collation.getD "binary").toLower
  guard (["binary", "nocase", "rtrim"].contains coll)
  guard (aff != .real && child.storageClass != .real && parent.storageClass != .real)
  let converted ← (aff.apply child).toOption
  if coll != "binary" then
    if let (.text a, .text b) := (converted, parent) then
      return (← collationBytes coll a) == (← collationBytes coll b)
  let truth ← (SelectWhere.checkedEqual converted parent).toOption
  return truth == .isTrue

variable {E : Type} {child parent : TableSchema Affinity E}

/-- Validate the catalog callback on the active part of this finite footprint.
No comparison is required for exempt children or NULL-bearing parent keys. -/
def comparisonsAgree (sem : TableSemantics SqlValue Affinity E)
    (pairs : List (child.Index × parent.Index))
    (cs : List (TableRow ValueModel.sqlValue child)) (ps : List (TableRow ValueModel.sqlValue parent)) :
    Bool :=
  let r := relation ValueModel.sqlValue sem pairs
  cs.all fun c => pairs.any (r.childNull c) || ps.all fun p =>
    pairs.any (r.parentNull p) || pairs.all fun k =>
      compareChild (parent.kind k.2) (parent.column k.2).collation (c.get k.1) (p.get k.2) ==
        some (r.equal c p k)

/-- No count is reported outside the supported comparison profile or if
the supplied total callback disagrees with it. Resolve the pairs first. -/
def checkedCount (sem : TableSemantics SqlValue Affinity E)
    (pairs : List (child.Index × parent.Index))
    (cs : List (TableRow ValueModel.sqlValue child)) (ps : List (TableRow ValueModel.sqlValue parent)) :
    Option Nat :=
  if comparisonsAgree sem pairs cs ps then some ((relation ValueModel.sqlValue sem pairs).count cs ps)
  else none

end Silmaril.SQLite.Relational.ForeignKey
