module

public import Silmaril.X86.Assembly.Defs
public import Silmaril.X86.PureLeaf.Defs

/-! Canonical x86-64 assembly literals for straight-line register bodies. -/

@[expose] public section

namespace Silmaril.X86.Assembly.Body

open Decompile (Decoded Region)

/-- Check the straight-line profile and report a one-based instruction index. -/
def checkProfile (instructions : List Ext.Instr) : Except String Unit :=
  loop 1 instructions
where
  scratch : Reg → Bool
    | .rax | .rcx | .rdx => true
    | _ => false
  supported : Ext.Instr → Bool
    | .movI32 dst _ | .mov .d (.reg dst) _ => scratch dst
    | .alu .d .xor (.reg dst) src => scratch dst && dst == src
    | _ => false
  loop (index : Nat) : List Ext.Instr → Except String Unit
    | [.ret] => .ok ()
    | [] => .error s!"instruction {index}: expected final ret"
    | .ret :: _ => .error s!"instruction {index}: ret must end the body"
    | instr :: rest =>
      if supported instr then loop (index + 1) rest
      else
        let rendered := (format instr).getD "unprintable instruction"
        .error s!"instruction {index}: outside the register body subset ({rendered})"

/-- The existing encoder chooses the canonical spelling of each parsed instruction. -/
def encode (instructions : List Ext.Instr) : List Byte :=
  instructions.flatMap Ext.encode

/-- Decode the complete byte span at origin zero. Addresses are byte offsets. -/
def decodeListing (bytes : List Byte) : Option (List Decoded) :=
  (⟨0, bytes⟩ : Region).decode? bytes.length

/-- The addressed decoder consumes the entire byte string and recovers the proposed instructions. -/
def RoundTrips (instructions : List Ext.Instr) (bytes : List Byte) : Prop :=
  (decodeListing bytes).map (List.map Decoded.instr) = some instructions

instance (instructions : List Ext.Instr) (bytes : List Byte) :
    Decidable (RoundTrips instructions bytes) :=
  inferInstanceAs (Decidable (_ = _))

/-- Preflight used for diagnostics. A literal carries the corresponding kernel proofs. -/
def validate (source : String) : Except String Unit := do
  let instructions ← parse source
  checkProfile instructions
  unless decide (RoundTrips instructions (encode instructions)) do
    throw "canonical encode/decode round-trip mismatch"

/-- The source, supported instructions, canonical bytes and complete decoding agree. -/
structure Literal (source : String) where
  instructions : List Ext.Instr
  parses : parse source = .ok instructions
  profile : checkProfile instructions = .ok ()
  roundTrip : RoundTrips instructions (encode instructions)

def Literal.bytes {source : String} (literal : Literal source) : List Byte :=
  encode literal.instructions

/-- The proof in `Literal` ensures the decode succeeds. -/
def Literal.listing {source : String} (literal : Literal source) : List Decoded :=
  (decodeListing literal.bytes).getD []

/-- The reported listing is the actual decoder result and projects to the parsed instructions. -/
theorem Literal.listing_correct {source : String} (literal : Literal source) :
    decodeListing literal.bytes = some literal.listing ∧
      literal.listing.map Decoded.instr = literal.instructions := by
  obtain ⟨rows, decoded, agrees⟩ := Option.map_eq_some_iff.mp literal.roundTrip
  simpa [Literal.listing, Literal.bytes, decoded] using And.intro decoded agrees

/-- Offer synthetic bytes to the existing pure-leaf checker at its zero-origin entry.
The SysV tag selects the checker profile. Consumers supply the runtime premises. -/
def Literal.functionObject {source : String} (literal : Literal source) : PureLeaf.FunctionObject :=
  ⟨⟨0, literal.bytes⟩, 0, .sysv64, []⟩

/-- The source text followed by the decoded listing with byte offsets and exact byte slices. -/
def Literal.report {source : String} (literal : Literal source) : String :=
  let rows := literal.listing.map fun entry =>
    let bytes := (literal.bytes.drop entry.addr).take entry.size
    s!"+{entry.addr} | {String.intercalate " " (bytes.map hexByte)} | {(format entry.instr).getD "?"}"
  String.intercalate "\n" (["Source", source, "", "Offset | Bytes | Decoded"] ++ rows)
where
  hexByte (byte : Byte) : String :=
    String.ofList [Nat.digitChar (byte.toNat / 16), Nat.digitChar (byte.toNat % 16)]

end Silmaril.X86.Assembly.Body
