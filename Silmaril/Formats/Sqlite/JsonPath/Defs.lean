module

public import Silmaril.Formats.Json.Raw

/-! # SQLite JSON path AST, resolution, and update semantics

Pinned to SQLite 3.54.1 (`src/json.c`: `jsonLookupStep`, `jsonCreateEditSubstructure`,
`jsonInsertIntoBlob`, `jsonRemoveFunc`, `jsonExtractFunc`, `jsonTypeFunc`,
`jsonArrayLengthFunc`).

The core seam (`resolveBy` / `resolve` and `updateBy` / `update`) operates over
`KeyedRawJson Key Scalar` (and `RawJson Scalar := KeyedRawJson String Scalar`),
preserving object member order and duplicate keys.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.JsonPath

universe u v

/-- One path step after the leading `$` in a SQLite JSON path.
For `quotedLabel`, `name` is the decoded member name. -/
inductive Step where
  | bareLabel (name : String)
  | quotedLabel (name : String)
  | index (i : Nat)
  | fromEnd (distance : Nat)
  | append
  deriving DecidableEq, Repr

/-- A full SQLite JSON path starting at `$`. The empty list `[]` denotes `$`. -/
abbrev Path := List Step

/-- Member name carried by an object-selection step, if any. -/
def Step.memberName? : Step → Option String
  | .bareLabel name => some name
  | .quotedLabel name => some name
  | .index _ | .fromEnd _ | .append => none

/-- True iff the step uses array bracket syntax (`[i]`, `[#-n]`, or `[#]`). -/
def Step.isArrayStep : Step → Bool
  | .index _ | .fromEnd _ | .append => true
  | .bareLabel _ | .quotedLabel _ => false

/-- True iff the path is non-empty and its last step is an array step.
Matches SQLite's `zPath[-1] == ']'` / `sqlite3_strglob("*]", ...)` check
for `json_array_insert`. -/
def Path.endsWithArray (path : Path) : Bool :=
  match path.getLast? with
  | some s => s.isArrayStep
  | none => false

/-- Errors reported by SQLite JSON path parsing and array-targeted mutations. -/
inductive PathError where
  | missingRoot
  | unexpectedChar (pos : Nat) (ch : Char)
  | emptyBareLabel (pos : Nat)
  | unterminatedQuote (pos : Nat)
  | invalidEscape (pos : Nat)
  | invalidArrayIndex (pos : Nat)
  | unterminatedBracket (pos : Nat)
  | nulInPath (pos : Nat)
  | notArray
  deriving DecidableEq, Repr

/-- SQLite's five path-mutation modes in `src/json.c`. -/
inductive EditMode where
  /-- `json_insert` (`JEDIT_INS`): insert only if the target does not exist. -/
  | insert
  /-- `json_replace` (`JEDIT_REPL`): replace only if the target already exists. -/
  | replace
  /-- `json_set` (`JEDIT_SET`): insert or replace. -/
  | set
  /-- `json_remove` (`JEDIT_DEL`): delete an existing target (root yields `removedRoot`). -/
  | remove
  /-- `json_array_insert` (`JEDIT_AINS`): insert into an array before the addressed element. -/
  | arrayInsert
  deriving DecidableEq, Repr

/-- Whether an edit mode inserts missing targets (`eEdit >= JEDIT_INS` in `sqlite3.c`). -/
def EditMode.createsMissing : EditMode → Bool
  | .insert | .set | .arrayInsert => true
  | .replace | .remove => false

/-- Result of a single-path update operation. -/
inductive UpdateOutcome (Key : Type v) (Scalar : Type u) where
  | value (doc : KeyedRawJson Key Scalar)
  | removedRoot
  deriving DecidableEq, Repr

/-! ## Single-path resolution (first-match semantics) -/

section Resolve

variable {Key : Type v} {Scalar : Type u} [BEq Key]

/-- Resolve one SQLite path step against a `KeyedRawJson` node.
Objects use first-match lookup on `encodeKey name`. Both `[#]` and `[#-0]`
yield `none` on read. -/
def resolveStepBy (encodeKey : String → Key) (root : KeyedRawJson Key Scalar) :
    Step → Option (KeyedRawJson Key Scalar)
  | .bareLabel name | .quotedLabel name =>
    match root with
    | .map entries =>
      let target := encodeKey name
      (entries.toEntries.find? (fun e => e.1 == target)).map Prod.snd
    | _ => none
  | .index i =>
    match root with
    | .list elems => elems.toList[i]?
    | _ => none
  | .fromEnd 0 => none
  | .fromEnd (n + 1) =>
    match root with
    | .list elems =>
      let items := elems.toList
      if n + 1 ≤ items.length then items[items.length - (n + 1)]? else none
    | _ => none
  | .append => none

/-- Resolve a full SQLite JSON path from `root`.
The empty path `$` returns `some root`. -/
def resolveBy (encodeKey : String → Key) (root : KeyedRawJson Key Scalar) :
    Path → Option (KeyedRawJson Key Scalar)
  | [] => some root
  | step :: rest =>
    match resolveStepBy encodeKey root step with
    | some child => resolveBy encodeKey child rest
    | none => none

/-- Resolve one SQLite path step against a `RawJson Scalar`. -/
def resolveStep (root : RawJson Scalar) (step : Step) : Option (RawJson Scalar) :=
  resolveStepBy id root step

/-- Resolve a full SQLite JSON path against a `RawJson Scalar`. -/
def resolve (root : RawJson Scalar) (path : Path) : Option (RawJson Scalar) :=
  resolveBy id root path

end Resolve

/-! ## Single-path updates (mutations) -/

section Update

variable {Key : Type v} {Scalar : Type u} [BEq Key]

/-- Internal step status distinguishing a completed edit, a no-op miss, and a path error. -/
inductive StepEditResult (Key : Type v) (Scalar : Type u) where
  | updated (doc : KeyedRawJson Key Scalar)
  | notFound
  | error (err : PathError)

/-- Build intermediate `{}` / `[]` substructure for a missing tail during
`insert`, `set`, or `arrayInsert` (`jsonCreateEditSubstructure` in `sqlite3.c`). -/
def createSubstructureBy (encodeKey : String → Key) (mode : EditMode)
    (val : KeyedRawJson Key Scalar) :
    Path → Except PathError (Option (KeyedRawJson Key Scalar))
  | [] => .ok (some val)
  | .bareLabel name :: rest | .quotedLabel name :: rest =>
    if mode == .arrayInsert && !Path.endsWithArray rest then
      .error .notArray
    else
      match createSubstructureBy encodeKey mode val rest with
      | .error e => .error e
      | .ok none => .ok none
      | .ok (some sub) => .ok (some (KeyedRawJson.mapOf [(encodeKey name, sub)]))
  | .index 0 :: rest | .fromEnd 0 :: rest | .append :: rest =>
    match createSubstructureBy encodeKey mode val rest with
    | .error e => .error e
    | .ok none => .ok none
    | .ok (some sub) => .ok (some (KeyedRawJson.listOf [sub]))
  | .index (_ + 1) :: _ | .fromEnd (_ + 1) :: _ =>
    .ok none

/-- Update the first entry matching `target` in an object's entry list. -/
def editObjEntries (target : Key)
    (editChild : KeyedRawJson Key Scalar → StepEditResult Key Scalar)
    (removeLeaf : Bool) :
    List (Key × KeyedRawJson Key Scalar) →
      Option (Except PathError (List (Key × KeyedRawJson Key Scalar)))
  | [] => none
  | (k, v) :: rest =>
    if k == target then
      if removeLeaf then
        some (.ok rest)
      else
        match editChild v with
        | .updated v' => some (.ok ((k, v') :: rest))
        | .notFound => some (.ok ((k, v) :: rest))
        | .error e => some (.error e)
    else
      match editObjEntries target editChild removeLeaf rest with
      | none => none
      | some (.error e) => some (.error e)
      | some (.ok rest') => some (.ok ((k, v) :: rest'))

/-- Update the element at index `idx` in a list (for edit, remove, or array-insert). -/
def editArrList (idx : Nat)
    (editChild : KeyedRawJson Key Scalar → StepEditResult Key Scalar)
    (removeLeaf : Bool) (insertBeforeLeaf : Option (KeyedRawJson Key Scalar)) :
    List (KeyedRawJson Key Scalar) →
      Except PathError (List (KeyedRawJson Key Scalar))
  | [] => .ok []
  | head :: tail =>
    match idx with
    | 0 =>
      if removeLeaf then
        .ok tail
      else
        match insertBeforeLeaf with
        | some ins => .ok (ins :: head :: tail)
        | none =>
          match editChild head with
          | .updated head' => .ok (head' :: tail)
          | .notFound => .ok (head :: tail)
          | .error e => .error e
    | n + 1 =>
      match editArrList n editChild removeLeaf insertBeforeLeaf tail with
      | .error e => .error e
      | .ok tail' => .ok (head :: tail')

/-- Resolve the target array position `(idx, inBounds)` for a bracket step on an array
of length `len`. Returns `none` if out of bounds for both read and append. -/
def resolveArrayEditIndex (len : Nat) : Step → Option Nat
  | .index i => if i ≤ len then some i else none
  | .fromEnd n => if n ≤ len then some (len - n) else none
  | .append => some len
  | .bareLabel _ | .quotedLabel _ => none

/-- Recursive non-root mutation mirroring `jsonLookupStep` in `sqlite3.c`.
`prevIsArray` tracks whether the step that entered `node` was an array step
(`zPath[-1] == ']'` in SQLite). -/
def editNonRootBy (encodeKey : String → Key) (mode : EditMode)
    (val : Option (KeyedRawJson Key Scalar)) (prevIsArray : Bool)
    (node : KeyedRawJson Key Scalar) :
    Path → StepEditResult Key Scalar
  | [] =>
    match mode with
    | .insert => .updated node
    | .replace | .set =>
      match val with
      | some v => .updated v
      | none => .updated node
    | .remove => .updated node
    | .arrayInsert =>
      if !prevIsArray then .error .notArray
      else .updated node
  | step :: rest =>
    match step with
    | .bareLabel name | .quotedLabel name =>
      match node with
      | .map entries =>
        let target := encodeKey name
        let items := entries.toEntries
        let removeLeaf := mode == .remove && rest.isEmpty
        match editObjEntries target (fun child => editNonRootBy encodeKey mode val false child rest)
            removeLeaf items with
        | some (.ok items') => .updated (KeyedRawJson.mapOf items')
        | some (.error e) => .error e
        | none =>
          if mode.createsMissing then
            if mode == .arrayInsert && !Path.endsWithArray rest then
              .error .notArray
            else
              match val with
              | none => .notFound
              | some v =>
                match createSubstructureBy encodeKey mode v rest with
                | .error e => .error e
                | .ok none => .notFound
                | .ok (some sub) =>
                  .updated (KeyedRawJson.mapOf (items ++ [(target, sub)]))
          else
            .notFound
      | _ => .notFound
    | .index _ | .fromEnd _ | .append =>
      match node with
      | .list elems =>
        let items := elems.toList
        let len := items.length
        match resolveArrayEditIndex len step with
        | none => .notFound
        | some idx =>
          if idx < len then
            let removeLeaf := mode == .remove && rest.isEmpty
            let insertBeforeLeaf :=
              if mode == .arrayInsert && rest.isEmpty then val else none
            match editArrList idx
                (fun child => editNonRootBy encodeKey mode val true child rest)
                removeLeaf insertBeforeLeaf items with
            | .error e => .error e
            | .ok items' => .updated (KeyedRawJson.listOf items')
          else
            -- `idx == len`: append position (`[#]`, `[#-0]`, or `[len]`)
            if mode.createsMissing then
              match val with
              | none => .notFound
              | some v =>
                match createSubstructureBy encodeKey mode v rest with
                | .error e => .error e
                | .ok none => .notFound
                | .ok (some sub) =>
                  .updated (KeyedRawJson.listOf (items ++ [sub]))
            else
              .notFound
      | _ => .notFound

/-- Unified typed update seam for SQLite JSON path mutations over `KeyedRawJson`. -/
def updateBy (encodeKey : String → Key) (mode : EditMode) (root : KeyedRawJson Key Scalar)
    (path : Path) (val : Option (KeyedRawJson Key Scalar)) :
    Except PathError (UpdateOutcome Key Scalar) :=
  match path with
  | [] =>
    match mode with
    | .insert | .arrayInsert => .ok (.value root)
    | .replace | .set =>
      match val with
      | some v => .ok (.value v)
      | none => .ok (.value root)
    | .remove => .ok .removedRoot
  | _ :: _ =>
    match editNonRootBy encodeKey mode val false root path with
    | .updated doc => .ok (.value doc)
    | .notFound => .ok (.value root)
    | .error e => .error e

/-- Unified typed update seam for SQLite JSON path mutations over `RawJson Scalar`. -/
def update (mode : EditMode) (root : RawJson Scalar) (path : Path)
    (val : Option (RawJson Scalar)) : Except PathError (UpdateOutcome String Scalar) :=
  updateBy id mode root path val

end Update

/-! ## SQLite JSON function operation wrappers -/

section Operations

variable {Key : Type v} {Scalar : Type u} [BEq Key]

/-- Single-path `json_extract(doc, path)` before SQL value projection. -/
def jsonExtract (root : RawJson Scalar) (path : Path) : Option (RawJson Scalar) :=
  resolve root path

/-- Multi-path `json_extract(doc, p1, p2, ...)` before JSON array rendering. -/
def jsonExtractMany (root : RawJson Scalar) (paths : List Path) : List (Option (RawJson Scalar)) :=
  paths.map (resolve root)

/-- `json_type(doc, path)` given a caller-supplied scalar type classifier
(e.g. `"null"`, `"true"`, `"false"`, `"integer"`, `"real"`, `"text"`). -/
def jsonType? (scalarType : Scalar → String) (root : RawJson Scalar) (path : Path) :
    Option String :=
  (resolve root path).map fun
    | .scalar s => scalarType s
    | .list _ => "array"
    | .map _ => "object"

/-- `json_array_length(doc, path)`: returns `some n` for an array of length `n`,
`some 0` for a present non-array, and `none` when `path` is not found. -/
def jsonArrayLength? (root : RawJson Scalar) (path : Path) : Option Nat :=
  (resolve root path).map fun
    | .list elems => elems.toList.length
    | _ => 0

/-- `json_insert(doc, path, val)` over `RawJson Scalar`. -/
def jsonInsert (root : RawJson Scalar) (path : Path) (val : RawJson Scalar) : RawJson Scalar :=
  match update .insert root path (some val) with
  | .ok (.value doc) => doc
  | _ => root

/-- `json_replace(doc, path, val)` over `RawJson Scalar`. -/
def jsonReplace (root : RawJson Scalar) (path : Path) (val : RawJson Scalar) : RawJson Scalar :=
  match update .replace root path (some val) with
  | .ok (.value doc) => doc
  | _ => root

/-- `json_set(doc, path, val)` over `RawJson Scalar`. -/
def jsonSet (root : RawJson Scalar) (path : Path) (val : RawJson Scalar) : RawJson Scalar :=
  match update .set root path (some val) with
  | .ok (.value doc) => doc
  | _ => root

/-- `json_remove(doc, path)` over `RawJson Scalar`.
Returns `none` iff `path = []` (`$`). -/
def jsonRemove (root : RawJson Scalar) (path : Path) : Option (RawJson Scalar) :=
  match update .remove root path none with
  | .ok (.value doc) => some doc
  | .ok .removedRoot => none
  | .error _ => some root

/-- `json_array_insert(doc, path, val)` over `RawJson Scalar`.
Returns `.error .notArray` when targeting a non-array element. -/
def jsonArrayInsert (root : RawJson Scalar) (path : Path) (val : RawJson Scalar) :
    Except PathError (RawJson Scalar) :=
  match update .arrayInsert root path (some val) with
  | .ok (.value doc) => .ok doc
  | .ok .removedRoot => .ok root
  | .error e => .error e

/-- Sequential multi-pair `json_insert(doc, p1, v1, p2, v2, ...)`. -/
def jsonInsertMany (root : RawJson Scalar) (edits : List (Path × RawJson Scalar)) :
    RawJson Scalar :=
  edits.foldl (fun doc (p, v) => jsonInsert doc p v) root

/-- Sequential multi-pair `json_replace(doc, p1, v1, p2, v2, ...)`. -/
def jsonReplaceMany (root : RawJson Scalar) (edits : List (Path × RawJson Scalar)) :
    RawJson Scalar :=
  edits.foldl (fun doc (p, v) => jsonReplace doc p v) root

/-- Sequential multi-pair `json_set(doc, p1, v1, p2, v2, ...)`. -/
def jsonSetMany (root : RawJson Scalar) (edits : List (Path × RawJson Scalar)) :
    RawJson Scalar :=
  edits.foldl (fun doc (p, v) => jsonSet doc p v) root

/-- Sequential multi-path `json_remove(doc, p1, p2, ...)`.
If any path removes the root (`$`), the result is `none`. -/
def jsonRemoveMany (root : RawJson Scalar) (paths : List Path) : Option (RawJson Scalar) :=
  paths.foldlM jsonRemove root

/-- Sequential multi-pair `json_array_insert(doc, p1, v1, p2, v2, ...)`. -/
def jsonArrayInsertMany (root : RawJson Scalar) (edits : List (Path × RawJson Scalar)) :
    Except PathError (RawJson Scalar) :=
  edits.foldlM (fun doc (p, v) => jsonArrayInsert doc p v) root

end Operations

/-! ## Conversion to ordinary `KeyedJsonPath` -/

/-- Lower an ordinary key/index step to `JsonStep`. Returns `none` for
end-relative (`[#-N]`) and append (`[#]`) steps. -/
def Step.toJsonStep? : Step → Option JsonStep
  | .bareLabel name | .quotedLabel name => some (.key name)
  | .index i => some (.index i)
  | .fromEnd _ | .append => none

/-- Lower a path of ordinary key/index steps to `JsonPath`. -/
def Path.toJsonPath? (path : Path) : Option JsonPath :=
  path.mapM Step.toJsonStep?

/-- Embed a `JsonStep` as a SQLite `Step` (using `quotedLabel` for keys). -/
def Step.ofJsonStep : JsonStep → Step
  | .key name => .quotedLabel name
  | .index i => .index i

/-- Embed a `JsonPath` as a SQLite `Path`. -/
def Path.ofJsonPath (path : JsonPath) : Path :=
  path.map Step.ofJsonStep

end Silmaril.Formats.Sqlite.JsonPath
