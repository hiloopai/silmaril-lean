module

import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Corpus.Data
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Corpus.Data
import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Defs

/-! # Upstream corpus readback

The fixture `Corpus.Data` holds the type-section payloads, memory-section payloads and
function bodies that the reference compiler writes for the upstream test corpus. Each
one decodes, and re-encoding the result with the T1 writers gives the same bytes. The reference compiler writes canonical bytes,
so none of the normalizations of `Decode.Defs` applies.
-/

namespace Silmaril.Wasm.Wax.Full.Binary.Decode.Corpus

meta section

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def unhex (s : String) : ByteArray :=
  let rec go : List Char → List UInt8
    | a :: b :: rest => (hexDigit a * 16 + hexDigit b).toUInt8 :: go rest
    | _ => []
  ⟨(go s.toList).toArray⟩

/-- Decode a type-section payload and re-encode it. -/
def typeBack (s : String) : Bool :=
  match run (vec recType "recursion group") (unhex s) with
  | .ok ts => match Binary.run (Binary.vec Binary.recType ts) with
    | .ok o => o.bytes == (unhex s).data
    | .error _ => false
  | .error _ => false

/-- Decode a memory-section payload and re-encode it. -/
def memoryBack (s : String) : Bool :=
  match run (vec (limits true) "memory") (unhex s) with
  | .ok ls => match Binary.run (Binary.vec Binary.limits ls) with
    | .ok o => o.bytes == (unhex s).data
    | .error _ => false
  | .error _ => false

/-- Decode a function body's `expr` and re-encode it. -/
def bodyBack (s : String) : Bool :=
  match exprOf (unhex s) with
  | .ok is => match Binary.run (Binary.expr is) with
    | .ok o => o.bytes == (unhex s).data
    | .error _ => false
  | .error _ => false

#guard Data.typeSections.length == 133 && Data.typeSections.all typeBack
#guard Data.memorySections.length == 10 && Data.memorySections.all memoryBack
#guard Data.bodies.length == 591 && Data.bodies.all bodyBack

end

end Silmaril.Wasm.Wax.Full.Binary.Decode.Corpus
