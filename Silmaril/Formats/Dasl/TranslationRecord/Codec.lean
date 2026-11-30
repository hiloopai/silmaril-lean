module

public import Silmaril.Formats.Dasl.TranslationRecord.Defs

@[expose] public section

namespace Silmaril.Formats.Dasl.TranslationRecord

def version : String := "silmaril/translation-record/v1"

namespace Shape

variable {Ref Name : Type}

def kind : Encode.TotalCodec Kind (Tree Ref Name) where
  encode
    | .pure => .string "pure"
    | .buffer => .string "buffer"
  decode?
    | .string "pure" => some .pure
    | .string "buffer" => some .buffer
    | _ => none
  recovers k := by cases k <;> rfl

def extent : Encode.TotalCodec Extent (Tree Ref Name) where
  encode e := Encode.list.encode
    [.i64 e.symbolTable, .i64 e.symbolIndex, .i64 e.va, .i64 e.fileOffset, .i64 e.size]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.i64 table, .i64 symbol, .i64 va, .i64 offset, .i64 size] =>
      some ⟨table, symbol, va, offset, size⟩
    | _ => none
  recovers _ := rfl

def profile : Encode.TotalCodec Profile (Tree Ref Name) where
  encode p := (Encode.listOf Encode.text).encode
    [p.sourceRepresentation, p.targetRepresentation, p.signature, p.abi, p.importState, p.effect]
  decode? tree := do
    match ← (Encode.listOf Encode.text).decode? tree with
    | [source, target, sig, abi, state, effect] => some ⟨source, target, sig, abi, state, effect⟩
    | _ => none
  recovers p := by cases p; simp [Encode.TotalCodec.recovers]

def decl : Encode.TotalCodec Decl (Tree Ref Name) where
  encode d := Encode.list.encode
    [.string d.id, kind.encode d.kind, extent.encode d.extent, profile.encode d.profile,
      .bytes d.sourceBytes.toByteArray, .string d.targetRef]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string id, k, span, p, .bytes code, .string target] =>
      return ⟨id, ← kind.decode? k, ← extent.decode? span, ← profile.decode? p, code.data.toList, target⟩
    | _ => none
  recovers d := by cases d; simp [Encode.TotalCodec.recovers]

def status : Encode.TotalCodec Status (Tree Ref Name) where
  encode
    | .candidate => Encode.list.encode [.string "candidate"]
    | .residual ids => Encode.list.encode [.string "residual", (Encode.listOf Encode.text).encode ids]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string "candidate"] => some .candidate
    | [.string "residual", ids] => return .residual (← (Encode.listOf Encode.text).decode? ids)
    | _ => none
  recovers s := by cases s <;> simp [Encode.TotalCodec.recovers]

def row : Encode.TotalCodec Row (Tree Ref Name) where
  encode r := Encode.list.encode
    [decl.encode r.decl, (Encode.listOf Encode.text).encode r.witnessIds,
      (Encode.listOf Encode.text).encode r.assumptionIds, status.encode r.status]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [d, witnesses, assumptions, state] =>
      return ⟨← decl.decode? d, ← (Encode.listOf Encode.text).decode? witnesses,
        ← (Encode.listOf Encode.text).decode? assumptions, ← status.decode? state⟩
    | _ => none
  recovers r := by cases r; simp [Encode.TotalCodec.recovers]

def record : Encode.TotalCodec Record (Tree Ref Name) where
  encode r := Encode.list.encode
    [.string version, CallGraph.Shape.provenance.encode r.provenance,
      (Encode.listOf row).encode r.rows]
  decode? tree := do
    let [.string tag, p, rows] ← Encode.list.decode? tree | none
    if tag ≠ version then none else
      return ⟨← CallGraph.Shape.provenance.decode? p, ← (Encode.listOf row).decode? rows⟩
  recovers r := by cases r; simp [Encode.TotalCodec.recovers]

end Shape

def wireEncode? (r : Record) : Option ByteArray := Wire.renderBounded? (Shape.record.encode r)

def wireDecode? (bytes : ByteArray) : Option Record := (Wire.parse? bytes).bind Shape.record.decode?

def checkWire (c : BodyChecker) (m : Manifest) (bytes : ByteArray) : Option Record :=
  (wireDecode? bytes).filter (check c m)

end Silmaril.Formats.Dasl.TranslationRecord
