module

public import Silmaril.Formats.Dasl.Json.Source.Thms
public import Silmaril.Formats.Dasl.Json.Index.Thms
public import Silmaril.Formats.Dasl.Json.Certificate.Thms
public meta import Lean.Elab.Term
public meta import Silmaril.Formats.Dasl.Json.Certificate.Elab
public meta import Silmaril.Formats.Dasl.Json.Elab.Scan
public meta import Silmaril.Prelude.Bytes.Elab.Defs
public meta import Silmaril.Formats.Dasl.Json.Defs

public meta section

namespace Silmaril.Formats.Dasl.Json.Elab

open Lean Meta Source Index

structure Request where
  name : Name
  path : JsonPath

structure PublishedPath where
  request : Request
  rhs : Expr
  theoremName : Name

private structure Context where
  root : Name
  input : ByteArray
  source : Expr
  mode : Mode

private structure Part where
  span : Span
  size : Nat
  seq : Expr
  proof : Expr

private inductive Route where
  | scalar (literal : Expr)
  | array (part : Part) (children : Array Nat)
  | object (index : Expr) (children : Std.HashMap String Nat)

private structure Node where
  span : Span
  value : Expr
  proof : Expr
  route : Route

private structure State where
  serial : Nat := 0
  nodes : Array Node := #[]
  layoutTokens : Std.HashMap (Expr × String) (Option Expr) := {}

private abbrev EmitM := ReaderT Context (StateRefT State MetaM)

private def tyValue := mkConst ``Value
private def tyString := mkConst ``String
private def tyNat := mkConst ``Nat
private def tyBool := mkConst ``Bool
private def tyBytes := mkConst ``KBytes
private def tyMembers := mkApp2 (mkConst ``Prod [0, 0]) tyString tyValue
private def lit := mkNatLit
private def truth := mkConst ``Bool.true
private def eq (type lhs rhs : Expr) := mkApp3 (mkConst ``Eq [1]) type lhs rhs
private def refl (type value : Expr) := mkApp2 (mkConst ``Eq.refl [1]) type value
private def someOf (type value : Expr) := mkApp2 (mkConst ``Option.some [0]) type value
private def noneOf (type : Expr) := mkApp (mkConst ``Option.none [0]) type
private def optionOf (type : Expr) := mkApp (mkConst ``Option [0]) type
private def finType (size : Nat) := mkApp (mkConst ``Fin) (lit size)
private def modeExpr : Mode → Expr
  | .json => mkConst ``Mode.json
  | .ndjson => mkConst ``Mode.ndjson
private def punct (char : Char) : Expr :=
  mkApp (mkConst ``Layout.punctuation) (mkApp (mkConst ``Char.ofNat) (lit char.toNat))
private def seqTy (item : Expr) (size : Nat) := mkApp2 (mkConst ``Sequence) item (lit size)
private def seqValue (part : Part) := mkApp2 (mkConst ``Sequence.value) (lit part.size) part.seq
private def nonempty (n : Nat) := mkApp (mkConst ``Nat.zero_lt_succ) (lit (n - 1))

private def addDef (name : Name) (type value : Expr) (expose := false) : MetaM Expr :=
  withExporting (isExporting := expose) do
    withOptions (Lean.Elab.async.set · false) do
      addDecl (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
      modifyEnv (addNoncomputable · name)
    return mkConst name

private def addProof (name : Name) (type value : Expr) : MetaM Expr := do
  KBytes.Elab.addThm name type value
  return mkConst name

private def fresh : EmitM Name := do
  let ctx ← read
  let serial := (← get).serial
  modify fun s => { s with serial := serial + 1 }
  return mkPrivateName (← getEnv) (.num (ctx.root ++ `_data) serial)

private def shareDef (type value : Expr) : EmitM Expr := do
  addDef (← fresh) type value

private def shareProof (type value : Expr) : EmitM Expr := do
  addProof (← fresh) type value

private def shareInferredProof (value : Expr) : EmitM Expr := do
  shareProof (← inferType value) value

private def checkEq (type lhs rhs : Expr) : EmitM Expr :=
  shareProof (eq type lhs rhs) (refl type rhs)

private def wf (bytes : Expr) := eq tyBool (mkApp (mkConst ``KBytes.wf) bytes) truth
private def len (bytes : Expr) := mkApp (mkConst ``KBytes.len) bytes

private structure ByteTree where
  size : Nat
  bytes : Expr
  valid : Expr

private partial def bytesTree (chunks : Array Nat) (width total start stop : Nat) : EmitM ByteTree := do
  if stop ≤ start + 1 then
    let size := min width (total - width * start)
    let bytes ← shareDef tyBytes (mkApp2 (mkConst ``KBytes.leaf) (lit size) (lit (chunks[start]?.getD 0)))
    return ⟨size, bytes, ← shareProof (wf bytes) (refl tyBool truth)⟩
  let mid := (start + stop) / 2
  let left ← bytesTree chunks width total start mid
  let right ← bytesTree chunks width total mid stop
  let size := left.size + right.size
  let bytes ← shareDef tyBytes (mkApp3 (mkConst ``KBytes.node) (lit size) left.bytes right.bytes)
  let valid := mkApp4 (mkConst ``KBytes.wf_append) left.bytes right.bytes left.valid right.valid
  return ⟨size, bytes, ← shareProof (wf bytes) valid⟩

private def rawText (span : Span) : EmitM (String × Expr × Expr) := do
  let ctx ← read
  let text ← match span.text ctx.input with
    | .ok text => pure text
    | .error msg => throwError msg
  let raw := mkStrLit text
  let packed := KBytes.Elab.encodeRange ctx.input span.start span.stop
  return (text, raw, lit packed)

private def packedRefl (packed : Expr) := refl (optionOf tyNat) (someOf tyNat packed)

-- Share source-independent facts starting at the second occurrence. Cap the
-- table for documents that use many different whitespace spellings.
private def layoutToken (kind : Expr) (text : String) (raw width packed : Expr) : EmitM (Option Expr) := do
  let key := (kind, text)
  let tokens := (← get).layoutTokens
  match tokens[key]? with
  | some (some proof) => return some proof
  | some none =>
    let mode := modeExpr (← read).mode
    let args := #[mode, kind, raw, width, packed]
    let proof ← shareProof (mkAppN (mkConst ``AtLayout.TokenChecks) args)
      (mkAppN (mkConst ``AtLayout.TokenChecks.mk)
        (args ++ #[refl tyNat width, refl tyNat packed, refl tyBool truth]))
    modify fun s => { s with layoutTokens := s.layoutTokens.insert key (some proof) }
    return some proof
  | none =>
    if tokens.size < 256 then
      modify fun s => { s with layoutTokens := s.layoutTokens.insert key none }
    return none

private def layout (kind : Expr) (span : Span) : EmitM Expr := do
  let ctx ← read
  let (text, raw, packed) ← rawText span
  let judgment := mkApp5 (mkConst ``AtLayout) ctx.source (modeExpr ctx.mode) kind (lit span.start) (lit span.stop)
  try
    let mode := modeExpr ctx.mode
    let start := lit span.start
    let width := lit (span.stop - span.start)
    let bytes := packedRefl packed
    let witness ←
      match ← layoutToken kind text raw width packed with
      | some token =>
        pure <| mkAppN (mkConst ``AtLayout.ofTokenChecks)
          #[ctx.source, mode, kind, raw, start, width, packed, token, bytes]
      | none =>
        pure <| mkAppN (mkConst ``AtLayout.checked)
          #[ctx.source, mode, kind, start, raw, bytes, refl tyBool truth]
    shareProof judgment witness
  catch ex =>
    throwError "layout at bytes {span.start}–{span.stop} ({repr text}): {ex.toMessageData}"

private def parsedType (ctx : Context) (span : Span) (value : Expr) :=
  mkApp5 (mkConst ``Parsed) ctx.source (modeExpr ctx.mode) (lit span.start) (lit span.stop) value

private def push (node : Node) : EmitM Nat := do
  let i := (← get).nodes.size
  modify fun s => { s with nodes := s.nodes.push node }
  return i

private def getNode (id : Nat) : EmitM Node := do
  let some node := (← get).nodes[id]? | throwError "internal error: unknown JSON node {id}"
  return node

private def tree (constructor : Name) (args : Array Expr := #[]) : Expr :=
  mkAppN (mkApp2 (mkConst constructor) (mkConst ``Empty) (mkConst ``Unit)) args

private def scalarExpr (raw : Expr) : Value → MetaM Expr
  | .null => pure (tree ``Tree.null)
  | .bool b => pure (tree ``Tree.bool #[toExpr b])
  | .string s => pure (tree ``Tree.string #[mkStrLit s])
  | .i64 bits => pure (tree ``Tree.i64 #[mkApp (mkConst ``UInt64.ofNat) (lit bits.toNat)])
  | .bytes _ => pure (tree ``Tree.bytes #[mkApp (mkConst ``String.toUTF8) raw])
  | _ => throwError "internal error: non-scalar JSON value"

private def emitScalar (span : Span) : EmitM Nat := do
  let ctx ← read
  let (text, raw, packed) ← rawText span
  let some scalar := scalarToken? text | throwError "unsupported JSON scalar at byte {span.start}"
  let literal ← scalarExpr raw scalar
  let value ← shareDef tyValue literal
  let accepted := refl (optionOf tyValue) (someOf tyValue value)
  let witness := mkAppN (mkConst ``Parsed.scalar)
    #[ctx.source, modeExpr ctx.mode, lit span.start, value, raw, packedRefl packed, accepted]
  let proof ← shareProof (parsedType ctx span value) witness
  push ⟨span, value, proof, .scalar literal⟩

private def ofArray (item : Expr) (values : List Expr) : EmitM Expr := do
  let array ← mkArrayLit item values
  shareDef (seqTy item values.length) (mkApp2 (mkConst ``Sequence.ofArray) item array)

private def elementsType (ctx : Context) (sep : Expr) (part : Part) :=
  mkAppN (mkConst ``Elements) #[ctx.source, modeExpr ctx.mode, sep, lit part.size,
    lit part.span.start, lit part.span.stop, part.seq]

private def membersType (ctx : Context) (part : Part) :=
  mkAppN (mkConst ``Members) #[ctx.source, modeExpr ctx.mode, lit part.size,
    lit part.span.start, lit part.span.stop, part.seq]

private def elementsEmpty (sep : Expr) (offset : Nat) : EmitM Part := do
  let ctx ← read
  let part := { span := ⟨offset, offset⟩, size := 0, seq := ← ofArray tyValue [], proof := truth }
  let witness := mkApp4 (mkConst ``Elements.empty) ctx.source (modeExpr ctx.mode) sep (lit offset)
  return { part with proof := ← shareProof (elementsType ctx sep part) witness }

private def elementsSingle (sep : Expr) (node : Node) : EmitM Part := do
  let ctx ← read
  let part := { span := node.span, size := 1, seq := ← ofArray tyValue [node.value], proof := truth }
  let witness := mkAppN (mkConst ``Elements.single) #[ctx.source, modeExpr ctx.mode, sep,
    lit part.span.start, lit part.span.stop, node.value, node.proof]
  return { part with proof := ← shareProof (elementsType ctx sep part) witness }

private def membersEmpty (offset : Nat) : EmitM Part := do
  let ctx ← read
  let part := { span := ⟨offset, offset⟩, size := 0, seq := ← ofArray tyMembers [], proof := truth }
  let witness := mkApp3 (mkConst ``Members.empty) ctx.source (modeExpr ctx.mode) (lit offset)
  return { part with proof := ← shareProof (membersType ctx part) witness }

private def membersSingle (span : Span) (value : Node) : EmitM (String × Part) := do
  let ctx ← read
  let (text, raw, packed) ← rawText span
  let some key := keyToken? text | throwError "unsupported JSON key at byte {span.start}"
  let keyExpr := mkStrLit key
  let accepted := refl (optionOf tyString) (someOf tyString keyExpr)
  let colon ← layout (punct ':') ⟨span.stop, value.span.start⟩
  let item := mkApp4 (mkConst ``Prod.mk [0, 0]) tyString tyValue keyExpr value.value
  let part := { span := ⟨span.start, value.span.stop⟩, size := 1, seq := ← ofArray tyMembers [item], proof := truth }
  let witness := mkAppN (mkConst ``Members.single) #[ctx.source, modeExpr ctx.mode,
    lit span.start, lit value.span.start, lit value.span.stop, keyExpr, value.value, raw,
    packedRefl packed, accepted, colon, value.proof]
  return (key, { part with proof := ← shareProof (membersType ctx part) witness })

private def joinParts (left right : Part) (sep : Expr) (members : Bool) : EmitM Part := do
  let ctx ← read
  let gap ← layout sep ⟨left.span.stop, right.span.start⟩
  let item := if members then tyMembers else tyValue
  let size := left.size + right.size
  let seq ← shareDef (seqTy item size) (mkApp5 (mkConst ``Sequence.append) item
    (lit left.size) (lit right.size) left.seq right.seq)
  let part := { span := ⟨left.span.start, right.span.stop⟩, size, seq, proof := truth }
  let args := if members then #[ctx.source, modeExpr ctx.mode] else #[ctx.source, modeExpr ctx.mode, sep]
  let witness := mkAppN (mkConst (if members then ``Members.append else ``Elements.append)) (args ++ #[
    lit left.span.start, lit left.span.stop, lit right.span.start, lit right.span.stop,
    lit left.size, lit right.size, left.seq, right.seq, nonempty left.size, nonempty right.size,
    left.proof, gap, right.proof])
  let type := if members then membersType ctx part else elementsType ctx sep part
  return { part with proof := ← shareProof type witness }

private partial def balancedParts (parts : Array Part) (sep : Expr) (members : Bool) (start stop : Nat) : EmitM Part := do
  if stop ≤ start + 1 then
    let some item := parts[start]? | throwError "internal error: missing sequence part"
    return item
  let mid := (start + stop) / 2
  let left ← balancedParts parts sep members start mid
  let right ← balancedParts parts sep members mid stop
  joinParts left right sep members

private structure KeyRoute where
  size : Nat
  data : Expr
  lo : Expr
  hi : Expr
  valid : Expr
  between : Expr
  count : Expr
  agrees : Expr

private def routeTy (item : Expr) := mkApp (mkConst ``Index.Map) item
private def routeKeys (item data : Expr) := mkApp2 (mkConst ``Index.Map.keys) item data
private def routeCount (item data : Expr) :=
  mkApp2 (mkConst ``Finset.card [0]) tyString (routeKeys item data)

private def routeValid (item data : Expr) := mkApp2 (mkConst ``Index.Map.Valid) item data
private def routeBetween (item data lo hi : Expr) := mkApp4 (mkConst ``Index.Map.Between) item data lo hi
private def routeAgrees (item data predicate : Expr) := mkApp3 (mkConst ``Index.Map.All) item data predicate

private def sourceKey (members : Part) (i : Expr) : Expr :=
  let pair := mkApp4 (mkConst ``Sequence.get) tyMembers (lit members.size) members.seq i
  mkApp3 (mkConst ``Prod.fst [0, 0]) tyString tyValue pair

private def sourceAgrees (members : Part) : MetaM Expr :=
  withLocalDeclD `key tyString fun key =>
    withLocalDeclD `i (finType members.size) fun i =>
      mkLambdaFVars #[key, i] (eq tyString (sourceKey members i) key)

private def decideOrder (op : Name) (left right : Expr) : MetaM Expr := do
  let instanceExpr := mkApp2 (mkConst op) left right
  let prop ← whnf (← inferType instanceExpr)
  return mkApp3 (mkConst ``of_decide_eq_true) prop.appArg! instanceExpr (refl tyBool truth)

private def objectEmpty (members : Part) : EmitM Expr := do
  let item := finType 0
  let data ← shareDef (routeTy item) (mkApp (mkConst ``Index.Map.empty) item)
  let valid := mkApp (mkConst ``Index.Map.empty_valid) item
  let count ← checkEq tyNat (routeCount item data) (lit 0)
  let agrees := mkApp2 (mkConst ``Index.Map.empty_all) item (← sourceAgrees members)
  shareDef (mkApp2 (mkConst ``Object) (lit 0) members.seq)
    (mkAppN (mkConst ``Object.mk) #[lit 0, members.seq, data, valid, count, agrees])

private def routeSingle (members : Part) (predicate : Expr) (key : String) (pos : Nat) : EmitM KeyRoute := do
  let item := finType members.size
  let k := mkStrLit key
  let less := mkApp2 (mkConst ``Nat.lt) (lit pos) (lit members.size)
  let h := mkApp3 (mkConst ``of_decide_eq_true) less
    (mkApp2 (mkConst ``Nat.decLt) (lit pos) (lit members.size)) (refl tyBool truth)
  let i := mkApp3 (mkConst ``Fin.mk) (lit members.size) (lit pos) h
  let data ← shareDef (routeTy item) (mkApp3 (mkConst ``Index.Map.single) item k i)
  let valid ← shareProof (routeValid item data) (mkApp3 (mkConst ``Index.Map.single_valid) item k i)
  let between ← shareProof (routeBetween item data k k) (mkApp3 (mkConst ``Index.Map.single_between) item k i)
  let count ← checkEq tyNat (routeCount item data) (lit 1)
  let agreement := refl tyString k
  let agrees ← shareProof (routeAgrees item data predicate)
    (mkApp5 (mkConst ``Index.Map.single_all) item k i predicate agreement)
  return ⟨1, data, k, k, valid, between, count, agrees⟩

private def routeJoin (item predicate : Expr) (left right : KeyRoute) : EmitM KeyRoute := do
  let size := left.size + right.size
  let data ← shareDef (routeTy item) (mkApp4 (mkConst ``Index.Map.join) item left.data right.data right.lo)
  let boundary := #[item, left.data, right.data, left.lo, left.hi, right.lo, right.hi]
  let ordered ← shareInferredProof (← decideOrder ``keyLT left.hi right.lo)
  let valid ← shareProof (routeValid item data) (mkAppN (mkConst ``Index.Map.join_valid) (boundary ++
    #[left.valid, right.valid, left.between, right.between, ordered]))
  let start ← shareInferredProof (← decideOrder ``keyLE left.lo right.lo)
  let stop ← shareInferredProof (← decideOrder ``keyLE left.hi right.hi)
  let between ← shareProof (routeBetween item data left.lo right.hi)
    (mkAppN (mkConst ``Index.Map.join_between) (boundary ++ #[left.between, right.between, start, stop]))
  let counted := mkAppN (mkConst ``Index.Map.join_count) (boundary ++ #[lit left.size, lit right.size,
    left.between, right.between, ordered, left.count, right.count])
  let count ← shareProof (eq tyNat (routeCount item data) (lit size)) counted
  let agrees ← shareProof (routeAgrees item data predicate) (mkAppN (mkConst ``Index.Map.join_all)
    #[item, predicate, left.data, right.data, right.lo, left.agrees, right.agrees])
  return ⟨size, data, left.lo, right.hi, valid, between, count, agrees⟩

private partial def balancedRoute (members : Part) (predicate : Expr) (keys : Array (String × Nat))
    (start stop : Nat) : EmitM KeyRoute := do
  if stop ≤ start + 1 then
    let some (key, pos) := keys[start]? | throwError "internal error: missing object member"
    return ← routeSingle members predicate key pos
  let mid := (start + stop) / 2
  let left ← balancedRoute members predicate keys start mid
  let right ← balancedRoute members predicate keys mid stop
  routeJoin (finType members.size) predicate left right

private def objectIndex (members : Part) (keys : Array (String × Nat)) : EmitM Expr := do
  if keys.isEmpty then return ← objectEmpty members
  let sorted := keys.qsort (fun x y => x.1 < y.1)
  let route ← balancedRoute members (← sourceAgrees members) sorted 0 sorted.size
  shareDef (mkApp2 (mkConst ``Object) (lit members.size) members.seq)
    (mkAppN (mkConst ``Object.mk) #[lit members.size, members.seq, route.data, route.valid, route.count, route.agrees])

private def elements (sep : Expr) (inside : Nat) (children : Array Nat) : EmitM Part := do
  if children.isEmpty then return ← elementsEmpty sep inside
  let parts ← children.mapM fun id => do elementsSingle sep (← getNode id)
  balancedParts parts sep false 0 parts.size

private partial def emit : Plan → EmitM Nat
  | .scalar span => emitScalar span
  | .array span inside items => do
    let ctx ← read
    let children ← items.mapM emit
    let part ← elements (punct ',') inside children
    let opening ← layout (punct '[') ⟨span.start, inside⟩
    let closing ← layout (punct ']') ⟨part.span.stop, span.stop⟩
    let value ← shareDef tyValue (seqValue part)
    let witness := mkAppN (mkConst ``Parsed.array) #[ctx.source, modeExpr ctx.mode,
      lit span.start, lit inside, lit part.span.stop, lit span.stop, lit part.size, part.seq,
      opening, part.proof, closing]
    let proof ← shareProof (parsedType ctx span value) witness
    push ⟨span, value, proof, .array part children⟩
  | .object span inside items => do
    let ctx ← read
    let mut children := {}
    let mut keys := #[]
    let mut parts := #[]
    for (keySpan, item) in items do
      let child ← emit item
      let (key, field) ← membersSingle keySpan (← getNode child)
      if (children : Std.HashMap String Nat).contains key then
        throwError "duplicate decoded JSON key {repr key} at byte {keySpan.start}"
      children := children.insert key child
      keys := keys.push (key, parts.size)
      parts := parts.push field
    let part ← if parts.isEmpty then membersEmpty inside else balancedParts parts (punct ',') true 0 parts.size
    let index ← objectIndex part keys
    let opening ← layout (punct '{') ⟨span.start, inside⟩
    let closing ← layout (punct '}') ⟨part.span.stop, span.stop⟩
    let value ← shareDef tyValue (mkApp3 (mkConst ``Object.value) (lit part.size) part.seq index)
    let witness := mkAppN (mkConst ``Parsed.object) #[ctx.source, modeExpr ctx.mode,
      lit span.start, lit inside, lit part.span.stop, lit span.stop, lit part.size, part.seq,
      opening, part.proof, closing, index]
    let proof ← shareProof (parsedType ctx span value) witness
    push ⟨span, value, proof, .object index children⟩

private def nextNode (node : Node) (step : JsonStep) : Option Nat :=
  match node.route, step with
  | .object _ children, .key key => children[key]?
  | .array _ children, .index index => children[index]?
  | _, _ => none

private def resolve (atNode : Nat) : JsonPath → EmitM (Option Node)
  | [] => some <$> getNode atNode
  | step :: rest => do
    let some child := nextNode (← getNode atNode) step | return none
    resolve child rest

private def routeEdge (root : Expr) (step : JsonStep) (decoded select law rhs : Expr) : EmitM Expr := do
  let checked ← checkEq (optionOf tyValue) select rhs
  return mkAppN (mkConst ``step_via) #[root, decoded, stepExpr step, select, rhs,
    refl tyValue decoded, law, checked]

private def edge (node : Node) (step : JsonStep) (rhs : Expr) : EmitM Expr := do
  let proof ← match node.route, step with
    | .object index _, .key key =>
      let key := mkStrLit key
      let decoded ← mkAppM ``Object.value #[index]
      let select ← mkAppM ``Object.find? #[index, key]
      let law ← mkAppM ``Object.value_key #[index, key]
      routeEdge node.value step decoded select law rhs
    | .array part _, .index index =>
      let i := lit index
      let select := mkApp4 (mkConst ``Sequence.get?) tyValue (lit part.size) part.seq i
      let law := mkApp3 (mkConst ``Sequence.value_index) (lit part.size) part.seq i
      routeEdge node.value step (seqValue part) select law rhs
    | _, _ => pure (refl (optionOf tyValue) rhs)
  let statement := eq (optionOf tyValue) (mkApp2 (mkConst ``step?) node.value (stepExpr step)) rhs
  shareProof statement proof

private def provePath (atNode : Nat) (rhs : Expr) : JsonPath → EmitM Expr
  | [] => do
    let node ← getNode atNode
    return mkApp (mkConst ``lookup_nil) node.value
  | step :: rest => do
    let node ← getNode atNode
    let proof ← match nextNode node step with
      | none => do
        let edge ← edge node step (noneOf tyValue)
        pure <| mkApp4 (mkConst ``lookup_missing) node.value (stepExpr step) (pathExpr rest) edge
      | some child => do
        let found ← getNode child
        let edge ← edge node step (someOf tyValue found.value)
        let tail ← provePath child rhs rest
        pure <| mkAppN (mkConst ``lookup_found) #[node.value, found.value, stepExpr step, pathExpr rest,
          rhs, edge, tail]
    let lhs := mkApp2 (mkConst ``lookup) node.value (pathExpr (step :: rest))
    shareProof (eq (optionOf tyValue) lhs rhs) proof

private def publishPath (rootId : Nat) (request : Request) : EmitM PublishedPath := do
  let ctx ← read
  let name := ctx.root ++ `paths ++ request.name
  let root := mkConst ctx.root
  let rhs ← match ← resolve rootId request.path with
    | none => pure (noneOf tyValue)
    | some node =>
      if request.path.isEmpty then pure (someOf tyValue root) else do
        let exposed ← match node.route with
          | .scalar literal => addDef (name ++ `value) tyValue literal true
          | _ => addDef (name ++ `value) tyValue node.value
        pure (someOf tyValue exposed)
  let path := pathExpr request.path
  let proof ← if request.path.isEmpty then pure (mkApp (mkConst ``lookup_nil) root) else do
    let proof ← provePath rootId rhs request.path
    let decoded := (← getNode rootId).value
    pure <| mkAppN (mkConst ``lookup_via) #[root, decoded, path, rhs, refl tyValue decoded, proof]
  let lhs := mkApp2 (mkConst ``lookup) root path
  let _ ← addProof name (eq (optionOf tyValue) lhs rhs) proof
  return ⟨request, rhs, name⟩

private def publishDocument (plan : Input) (requests : Array Request) : EmitM (Array PublishedPath) := do
  let ctx ← read
  let width := KBytes.Elab.chunkSize
  let chunks := KBytes.Elab.chunksOf ctx.input width
  let bytes ← bytesTree chunks width ctx.input.size 0 chunks.size
  let _ ← addDef (ctx.root ++ `source) tyBytes bytes.bytes
  let size := lit ctx.input.size
  let _ ← addProof (ctx.root ++ `sourceSize) (eq tyNat (len ctx.source) size) (refl tyNat size)
  let (rootId, witness) ← match plan with
    | .json plan => do
      let rootId ← emit plan
      let root ← getNode rootId
      let leading ← layout (mkConst ``Layout.trivia) ⟨0, root.span.start⟩
      let trailing ← layout (mkConst ``Layout.trivia) ⟨root.span.stop, ctx.input.size⟩
      pure (rootId, mkAppN (mkConst ``Document.json) #[ctx.source, lit root.span.start, lit root.span.stop,
        root.value, bytes.valid, leading, root.proof, trailing])
    | .ndjson rows => do
      let children ← rows.mapM emit
      let part ← elements (mkConst ``Layout.lineBreak) 0 children
      let value ← shareDef tyValue (seqValue part)
      let rootId ← push ⟨part.span, value, part.proof, .array part children⟩
      if rows.isEmpty then
        pure (rootId, mkApp3 (mkConst ``Document.ndjsonEmpty) ctx.source bytes.valid (refl tyNat (lit 0)))
      else
        let leading ← layout (mkConst ``Layout.trivia) ⟨0, part.span.start⟩
        let trailing ← layout (mkConst ``Layout.lineEnd) ⟨part.span.stop, ctx.input.size⟩
        pure (rootId, mkAppN (mkConst ``Document.ndjson) #[ctx.source, lit part.span.start, lit part.span.stop,
          lit part.size, part.seq, bytes.valid, leading, nonempty part.size, part.proof, trailing])
  let root ← getNode rootId
  let value ← addDef ctx.root tyValue root.value
  let type := mkApp3 (mkConst ``Document) ctx.source (modeExpr ctx.mode) value
  let _ ← addProof (ctx.root ++ `parsed) type witness
  requests.mapM (publishPath rootId)

/-- Emit a captured source, a DASL value, a kernel-checked source judgment and
named equations for the requested paths. Internal byte and index nodes are private. -/
def emitImport (root : Name) (input : ByteArray) (mode : Mode) (requests : Array Request) :
    MetaM (Array PublishedPath) := do
  let opts ← getOptions
  let plan ← match profileit "DASL scan and plan" opts (fun _ => scan input mode) with
    | .ok plan => pure plan
    | .error msg => throwError msg
  let ctx := { root, input, source := mkConst (root ++ `source), mode }
  let action := (publishDocument plan requests).run ctx
  -- The elaborator performs many bounded checks in one command. Scale its
  -- aggregate budget without changing the options used for kernel declarations.
  withTheReader Core.Context (fun core =>
    { core with maxHeartbeats := core.maxHeartbeats * (1 + input.size / 4096) }) do
    profileitM Exception "DASL emission" opts (action.run' {})

end Silmaril.Formats.Dasl.Json.Elab
