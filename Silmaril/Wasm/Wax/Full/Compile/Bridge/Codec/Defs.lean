module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
public import Silmaril.Wasm.Binary.Core.Decode
public import Silmaril.Wasm.Binary.Core.CompactImportsDecode
public import Silmaril.Wasm.Region.ByteMap.Equality.Thms

@[expose] public section

/-! # Wax full lowering, T7: byte-level entry points of the bridge

The module bridge (`Bridge.Module`) works on syntax. These are its byte-level entry
points, for the compiler and the decompiler:

* `encodeCore m l`: a Core module (with a layout) written by the Wax module writer
  (`Full.Compile.Binary.Module`);
* `decodeTarget b`: bytes read by the repository's certified Core decoder
  (`Binary.Core.decode?`, sound by `decode?_sound`), then embedded as a target module;
* `encodeChecked o`: a target output whose payload is in the shared Core domain, written
  by the Wax writer, and the bytes read back by the decoder of its framing, which must
  return exactly the payload's Core projection (`moduleEq`).

They call the existing codecs and do not reimplement either. Structure (`Bridge.Module`)
and encoding are kept apart: the bridge theorems are about syntax, and these functions
add only the runs of the two codecs and the comparison. `Codec.Thms` states what they
mean in the specification's binary grammar.
-/

namespace Silmaril.Wasm.Wax.Full.Bridge

/-- Decidable equality of Core instruction sequences, from the total comparison of
`Region.ByteMap.Equality`. -/
def exprEq (a b : Wasm.Expr) : Bool := decide (a = b)

def elemModeEq : Wasm.ElemMode → Wasm.ElemMode → Bool
  | .passive, .passive | .declarative, .declarative => true
  | .active x o, .active y p => x == y && exprEq o p
  | _, _ => false

def dataModeEq : Wasm.DataMode → Wasm.DataMode → Bool
  | .passive, .passive => true
  | .active x o, .active y p => x == y && exprEq o p
  | _, _ => false

def listEq {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && listEq f as bs
  | _, _ => false

/-- Structural equality of Core modules (`Wasm.Module` derives only `Repr`). -/
def moduleEq (m n : Wasm.Module) : Bool :=
  m.types == n.types && m.imports == n.imports && m.tags == n.tags &&
  listEq (fun g h => g.type == h.type && exprEq g.init h.init) m.globals n.globals &&
  m.memories == n.memories &&
  listEq (fun s t => s.type == t.type && exprEq s.init t.init) m.tables n.tables &&
  listEq (fun f g => f.type == g.type && f.locals == g.locals && exprEq f.body g.body)
    m.funcs n.funcs &&
  listEq (fun d e => d.bytes.data == e.bytes.data && dataModeEq d.mode e.mode) m.data n.data &&
  listEq (fun d e => d.type == e.type && listEq exprEq d.init e.init && elemModeEq d.mode e.mode)
    m.elems n.elems &&
  m.start == n.start && m.exports == n.exports

/-- A bridge failure as a message. -/
def NonRep.message (e : NonRep) : String := s!"not representable in Core syntax: {repr e}"

/-- How the import section is framed. The Core 3.0 binary grammar (`Binary.Core.Encodes`)
has only plain imports; the compact import section (`group1`/`group2`) is the extension
grammar `Binary.Core.CompactImports.Encodes`. -/
inductive Framing where
  | core
  | compactImports
  deriving Repr, DecidableEq, Inhabited

/-- The framing an encoding choice selects: any import group makes it compact. -/
def framing (e : Target.Encoding) : Framing :=
  if e.importGroups.all (· == .single) then .core else .compactImports

/-- Why a checked encoding failed. The four classes are kept apart:

* `nonRep e`: the module is outside the shared Core domain. `e` separates proposal
  features (`NonRep.feature`), hints (`NonRep.hint`) and the other obstacles;
* `writer msg`: the Wax writer refused (a field too large for its wire format);
* `readback`: the certified decoder of the layout's framing did not return the module's
  Core projection.

Custom sections are not a failure class. The `name` section, the `metadata.code.*`
sections (hints, priorities) and `target_features` are written from `Target.Metadata`,
and both binary grammars admit custom sections anywhere. -/
inductive CodecError where
  | nonRep (e : NonRep)
  | writer (msg : String)
  | readback
  deriving Repr

/-- A Core module and its layout, written by the Wax module writer. -/
def encodeCore (m : Wasm.Module) (l : Layout := Layout.plain m) : Except String ByteArray :=
  match toTargetModule m l with
  | .ok t => Full.Binary.moduleBytes t
  | .error e => .error e.message

/-- Bytes read by the certified Core decoder and embedded with the plain layout (for the
decompiler: the result is the target module of the module the bytes encode). -/
def decodeTarget (b : ByteArray) : Except String Target.Module :=
  match Binary.Core.decode? b with
  | none => .error "the Core decoder rejects the bytes"
  | some m =>
    match toTarget m with
    | .ok t => .ok t
    | .error e => .error e.message

/-- A target output whose payload is in the shared Core domain, written by the Wax
writer with its metadata and encoding. The bytes are read back by the decoder of the
output's framing, which must return exactly the payload's Core projection: the certified,
complete `Binary.Core.decode?` for `Framing.core`, and the sound compact-import decoder
for `Framing.compactImports`. -/
def encodeChecked (o : Target.Output) : Except CodecError ByteArray :=
  match toCoreModule o.payload with
  | .error e => .error (.nonRep e)
  | .ok (m, _) =>
    match Full.Binary.outputBytes o with
    | .error s => .error (.writer s)
    | .ok b => checkReadback m (framing o.encoding) b
where
  /-- Read `b` back with the decoder of the framing and compare with `m`. -/
  checkReadback (m : Wasm.Module) (f : Framing) (b : ByteArray) : Except CodecError ByteArray :=
    match f with
    | .core => if (Binary.Core.decode? b).any (moduleEq m) then .ok b else .error .readback
    | .compactImports =>
      match Binary.Core.CompactImports.Decode.decodeModule b with
      | .ok m' => if moduleEq m m' then .ok b else .error .readback
      | .error _ => .error .readback

end Silmaril.Wasm.Wax.Full.Bridge
