module

public import Silmaril.Formats.MultipartData.Thms
public meta import Silmaril.Formats.MultipartData.Defs
public meta import Silmaril.Formats.Json.Raw
public meta import Silmaril.Formats.Json.Thms
public meta import Silmaril.Formats.MultipartData.Emit
public meta import Lean.ToExpr

/-! # Inline JSON data declarations

```
public import Silmaril.Formats.MultipartData.Json

json_data literalName := r#"[0,1,2,{"hello":[0,1,2,3,4,5,6,7]}]"# exposing [3, "hello", 5]
```

This defines `literalName`, `literalName_3_hello_5`, `literalName_3_hello_5.path`, and the
theorem `literalName_3_hello_5.get?_path : literalName.get? literalName_3_hello_5.path =
some literalName_3_hello_5`. The kernel checks that theorem by walking, at each step, only
the elements before the selected one.

Every emitted body is bounded, so large documents need no raised limits. Strings, keys, and
containers heavier than 32 cells become named constants: `literalName.node_<i>_<j>…` for the
value at child positions `i, j, …`, where object members count by position, and
`literalName.string_…` and `literalName.key_…` for long code-unit lists. A long element
list is split into `<owner>.group_<n>` leaves joined by `<owner>.branch_<level>_<n>`
definitions (see `Emit.chunkedList`), and the root refers to the top one. A selected value
is the same expression as at its position, so it is a constant reference whenever that
value is named.

The input is a Lean string literal containing one document for `Silmaril.Formats.Json.parse?`
with its `.rfc8259` dialect. Values retain its decimal representation, object order, and
UTF-16 code units. Duplicate decoded keys fail validation throughout the document.

Selectors are zero-based `num` for indices, Lean `str` for Unicode keys, or
`utf16[0xd800, ...]` for exact code units. An empty selector `[]` emits an alias with suffix
`__root`. The ordinary Lean namespace and `_root_.` rules apply to the declaration identifier.
Simple ASCII letter/digit keys use readable suffixes. Other keys use `__k` followed by four
hex digits per UTF-16 unit. All output names are checked before adding declarations.
-/

public meta section
namespace Silmaril.Formats.MultipartData

open Lean Elab Command

private def keySuffix (key : Json.Units) : String :=
  let chars := key.map fun u => Char.ofNat u.toNat
  if (chars.head?.any Char.isAlpha) && chars.all Char.isAlphanum then
    "_" ++ String.ofList chars
  else
    let hex := key.flatMap fun u => (List.range 4).map fun i =>
      let digit := u.toNat / 16 ^ (3 - i) % 16
      Char.ofNat (if digit < 10 then 48 + digit else 87 + digit)
    "__k" ++ String.ofList hex

private def pathSuffix : Path → String
  | [] => "__root"
  | steps => String.join <| steps.map fun
    | .index i => "_" ++ toString i
    | .key k => keySuffix k

private def withSuffix (name : Name) (suffix : String) : Name :=
  let view := extractMacroScopes name
  match view.name with
  | .str ns last => { view with name := .str ns (last ++ suffix) }.review
  | _ => name

private def valueType : Expr := mkConst ``Value
private def unitsType : Expr := mkConst ``Json.Units
private def scalarType : Expr := mkApp (mkConst ``Json.Scalar) (mkConst ``Json.Decimal)

/-- Strings, keys, and compound values whose weight exceeds this are emitted as named
constants. A value's weight counts its scalars, code units, and containers; a named
constant counts as one. -/
private def inlineWeight : Nat := 32

private abbrev EmitM := StateM (Array Emit.Definition)

/-- Recorded expressions by child position, with the element list of a container. -/
private abbrev Picked := Std.HashMap (Array Nat) (Expr × Option Expr)

private def define (name : Name) (type value : Expr) : EmitM Expr := do
  modify (·.push { name, type, value })
  return mkConst name

/-- Code units, inline when at most `inlineWeight` and otherwise as the constant `owner`. -/
private def unitsExpr (owner : Name) (units : Json.Units) : EmitM (Expr × Nat) := do
  let elems := units.toArray.map fun u => (toExpr u, 1)
  if units.length ≤ inlineWeight then
    return (Emit.consList (mkConst ``UInt16) (elems.map (·.1)), 1 + units.length)
  return (← define owner unitsType (← Emit.chunkedList owner (mkConst ``UInt16) elems), 1)

private def scalarExpr (s : Json.Scalar Json.Decimal) (string : Expr) : Expr :=
  mkApp3 (mkConst ``RawSyn.scalar [0, 0]) unitsType scalarType <| match s with
  | none => mkApp (mkConst ``Option.none [0]) atomType
  | some atom => mkApp2 (mkConst ``Option.some [0]) atomType <| match atom with
    | .bool b => mkApp2 (mkConst ``Json.Atom.bool) decimalType (toExpr b)
    | .string _ => mkApp2 (mkConst ``Json.Atom.string) decimalType string
    | .number d => mkApp2 (mkConst ``Json.Atom.number) decimalType
        (mkApp3 (mkConst ``Json.Decimal.mk) (toExpr d.negative) (mkNatLit d.coefficient)
          (toExpr d.exponent))
where
  decimalType := mkConst ``Json.Decimal
  atomType := mkApp (mkConst ``Json.Atom) decimalType

/-- `_i_j…` for the child positions `#[i, j, …]`. Object members count by position. -/
private def positionSuffix (pos : Array Nat) : String :=
  String.join (pos.toList.map fun i => "_" ++ toString i)

/-- Positions of the steps of `path` in `root`; a key selects its first member. -/
private def positions : Value → Path → Array Nat → Option (Array Nat)
  | _, [], acc => some acc
  | .list xs, .index i :: rest, acc => do positions (← xs.toList[i]?) rest (acc.push i)
  | .map xs, .key k :: rest, acc => do
    let i ← xs.toEntries.findIdx? (·.1 == k)
    positions (← xs.toEntries[i]?).2 rest (acc.push i)
  | _, _, _ => none

/-- Emit the expression of `value` at child positions `pos` of `root`, returning it with its
weight. Values heavier than `inlineWeight` become `root.node<pos>`, whose element list
`chunkedList` splits; `root` itself is always a constant. Long strings become
`root.string<pos>` and long member keys `root.key<pos>`. Children are emitted before their
parents. At the positions in `wanted`, the expression and a container's element list are
recorded. -/
private partial def valueExpr (root : Name) (wanted : Std.HashSet (Array Nat))
    (pos : Array Nat) (value : Value) : StateT Picked EmitM (Expr × Nat) := do
  let name := if pos.isEmpty then root else root ++ .mkSimple ("node" ++ positionSuffix pos)
  let ((expr, weight), list) ← match value with
    | .scalar s => do
      let (string, weight) ← match s with
        | some (.string units) =>
          unitsExpr (root ++ .mkSimple ("string" ++ positionSuffix pos)) units
        | _ => pure (mkConst ``Unit.unit, 0)
      pure ((scalarExpr s string, 1 + weight), none)
    | .list xs => do
      let elems ← xs.toList.toArray.mapIdxM fun i x => valueExpr root wanted (pos.push i) x
      compound name ``KeyedRawJson.listOf valueType elems
    | .map xs => do
      let pairType := mkApp2 (mkConst ``Prod [0, 0]) unitsType valueType
      let elems ← xs.toEntries.toArray.mapIdxM fun i (k, v) => do
        let keyName := root ++ .mkSimple ("key" ++ positionSuffix (pos.push i))
        let (key, keyWeight) ← unitsExpr keyName k
        let (value, weight) ← valueExpr root wanted (pos.push i) v
        pure (mkApp4 (mkConst ``Prod.mk [0, 0]) unitsType valueType key value, keyWeight + weight)
      compound name ``KeyedRawJson.mapOf pairType elems
  let (expr, weight) ← if pos.isEmpty || weight > inlineWeight then
      pure ((← define name valueType expr), 1)
    else pure (expr, weight)
  if wanted.contains pos then modify (·.insert pos (expr, list))
  return (expr, weight)
where
  /-- A container over `elems`, with its element list chunked under `name` when large. -/
  compound (name ctor : Name) (elemType : Expr) (elems : Array (Expr × Nat)) :
      StateT Picked EmitM ((Expr × Nat) × Option Expr) := do
    let weight := elems.foldl (· + ·.2) 1
    let list ← if weight ≤ inlineWeight then pure (Emit.consList elemType (elems.map (·.1)))
      else Emit.chunkedList name elemType elems
    return ((mkApp3 (mkConst ctor [0, 0]) unitsType scalarType list, weight), some list)

private def stepType : Expr := mkApp (mkConst ``KeyedJsonStep [0]) unitsType

/-- The steps of `path`, with the argument expression of each step. -/
private def pathExpr (owner : Name) (path : Path) : EmitM (Expr × Array Expr) := do
  let steps ← path.toArray.mapIdxM fun i => fun
    | .index n => pure (mkNatLit n, 1)
    | .key k => unitsExpr (owner ++ .mkSimple s!"key_{i}") k
  let elems := (path.toArray.zip steps).map fun
    | (.index _, (n, w)) => (mkApp2 (mkConst ``KeyedJsonStep.index [0]) unitsType n, w)
    | (.key _, (k, w)) => (mkApp2 (mkConst ``KeyedJsonStep.key [0]) unitsType k, w)
  return (← Emit.chunkedList owner stepType elems, steps.map (·.1))

/-- A proof of `root.get? path = some selected`, chaining `get?_listOf_index` and
`get?_mapOf_key` along `pos`. The kernel decides each step's lookup on the recorded
element list. -/
private def lookupProof (beq root path selected : Expr)
    (steps : Array (KeyedJsonStep Json.Units × Expr))
    (pos : Array Nat) (picked : Picked) : Expr := Id.run do
  let optionType := mkApp (mkConst ``Option [0]) valueType
  let some (e : Expr) := mkApp2 (mkConst ``Option.some [0]) valueType e
  let get (value rest : Expr) :=
    mkApp5 (mkConst ``RawSyn.get? [0, 0]) unitsType scalarType beq value rest
  let drop (k : Nat) := mkApp3 (mkConst ``List.drop [0]) stepType (mkNatLit k) path
  let refl (e : Expr) := mkApp2 (mkConst ``Eq.refl [1]) optionType e
  let mut proof := refl (some selected)
  for ((step, arg), k) in steps.zipIdx.reverse do
    let (parent, list) := picked.getD (pos.extract 0 k) (root, none)
    let child := (picked.getD (pos.extract 0 (k + 1)) (root, none)).1
    let lemmaName := match step with
      | .index _ => ``get?_listOf_index
      | .key _ => ``get?_mapOf_key
    let step := mkAppN (mkConst lemmaName)
      #[list.getD root, arg, child, drop (k + 1), refl (some child)]
    let lhs := if k == 0 then get root path else get parent (drop k)
    proof := mkAppN (mkConst ``Eq.trans [1])
      #[optionType, lhs, get child (drop (k + 1)), some selected, step, proof]
  return proof

/-- Emit a validated JSON plan. The root and each large child are constants with bounded
bodies. Each selected value is a constant `root<suffix>` with its exact path
`root<suffix>.path` and the kernel-checked lookup `root<suffix>.get?_path`. -/
def emitJson (root : Name) (plan : Plan) : CommandElabM Unit := do
  let beq ← liftTermElabM <| Meta.synthInstance (mkApp (mkConst ``BEq [0]) unitsType)
  let parts ← plan.parts.toArray.mapM fun part => do
    let some pos := positions plan.root part.path #[]
      | throwError "json_data: no value at path {repr part.path}"
    pure (part, pos)
  let wanted := Std.HashSet.ofList <| parts.toList.flatMap fun (_, pos) =>
    (List.range (pos.size + 1)).map (pos.extract 0 ·)
  let ((_, picked), defs) :=
    (valueExpr root wanted #[] plan.root |>.run {} |>.run #[]).run
  let selections : EmitM Unit := do
    for (part, pos) in parts do
      let name := withSuffix root (pathSuffix part.path)
      let value := if part.path.isEmpty then mkConst root
        else (picked.getD pos (mkConst root, none)).1
      let selected ← define name valueType value
      let pathName := name ++ `path
      let (steps, args) ← pathExpr pathName part.path
      let path ← define pathName (mkConst ``Path) steps
      let optionType := mkApp (mkConst ``Option [0]) valueType
      let type := mkApp3 (mkConst ``Eq [1]) optionType
        (mkApp5 (mkConst ``RawSyn.get? [0, 0]) unitsType scalarType beq (mkConst root) path)
        (mkApp2 (mkConst ``Option.some [0]) valueType selected)
      let value :=
        lookupProof beq (mkConst root) path selected (part.path.toArray.zip args) pos picked
      modify (·.push { name := name ++ .mkSimple "get?_path", type, value, kind := .thm })
  Emit.definitions (selections.run defs).2

declare_syntax_cat multipartStep
syntax num : multipartStep
syntax str : multipartStep
syntax "utf16[" num,* "]" : multipartStep
syntax multipartPath := "[" multipartStep,* "]"

private def elabPath (path : TSyntax `Silmaril.Formats.MultipartData.multipartPath) : CommandElabM Path := do
  let `(multipartPath| [$steps,*]) := path | throwUnsupportedSyntax
  steps.getElems.toList.mapM fun
    | `(multipartStep| $i:num) => pure (.index i.getNat)
    | `(multipartStep| $key:str) => pure (.key (Json.stringUnits key.getString))
    | `(multipartStep| utf16[$units,*]) => do
      let key ← units.getElems.toList.mapM fun (u : TSyntax `num) => do
        let n := u.getNat
        unless n < 65536 do throwErrorAt u "expected a UTF-16 code unit (0–65535)"
        pure (UInt16.ofNat n)
      pure (.key key)
    | _ => throwUnsupportedSyntax

syntax (name := jsonData) "json_data " ident " := " str (&" exposing " multipartPath,+)? : command

@[command_elab jsonData] def elabJsonData : CommandElab := fun stx => do
  let `(json_data $id:ident := $text:str $[exposing $paths,*]?) := stx | throwUnsupportedSyntax
  let (root, _) ← mkDeclName (← getCurrNamespace) { visibility := .public } id.getId
  let some value := Json.parse? ⟨text.getString.toUTF8⟩
    | throwErrorAt text "json_data: expected a complete RFC JSON document"
  let selectors ← paths.toList.flatMap (fun p => p.getElems.toList) |>.mapM elabPath
  match validate value selectors with
  | .ok plan => emitJson root plan
  | .error .duplicateKeys => throwErrorAt text "json_data: duplicate object keys"
  | .error (.missingPath path) => throwError "json_data: no value at path {repr path}"

end Silmaril.Formats.MultipartData
