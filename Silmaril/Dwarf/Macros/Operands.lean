module

public import Silmaril.Dwarf.Macros.Objects

/-! # Cross-object string operands (§6.3.2.1 and erratum 211102.1) -/

@[expose] public section
namespace Silmaril.Dwarf.Macros

/-- Uses the ordinary CU's string-offset base or the split CU's own table. -/
def indexAttribute (n : Nat) : Info.Attribute := ⟨0x03, 0x1a, .unsigned n⟩

/-- Inside imported supplementary units, local pointers still denote that
object. Supplementary indices needing another CU are outside the profile. -/
inductive OperandBytes (home : Home) (peer : Option Peer) : Bool → Operand → Bytes → Prop where
  | literal (owner bs) : OperandBytes home peer owner (.literal bs) bs
  | localString {off bs} : home.source.cu.header.id.space ≠ .dwo →
      Info.StoredString home.image.sections ⟨.str, off⟩ bs →
      OperandBytes home peer false (.localString off) bs
  | indexed {n bs} : Info.StringValue home.image.infoContext home.source.cu (indexAttribute n) bs →
      OperandBytes home peer false (.indexed n) bs
  | supplementary {p off bs} : home.source.cu.header.id.space ≠ .dwo → peer = some p →
      Info.StoredString p.image.sections ⟨.str, off⟩ bs →
      OperandBytes home peer false (.supplementary off) bs
  | peerLocal {p off bs} : peer = some p → Info.StoredString p.image.sections ⟨.str, off⟩ bs →
      OperandBytes home peer true (.localString off) bs

def peerText (peer : Option Peer) (off : Nat) : Except Error Bytes := do
  let p ← requireSome "supplementary object" peer
  (Info.stringAt p.image.sections ⟨.str, off⟩).mapError .info

def text (home : Home) (peer : Option Peer) : Bool → Operand → Except Error Bytes
  | _, .literal bs => .ok bs
  | false, .indexed i => (home.image.infoContext.string home.source.cu (indexAttribute i)).mapError .info
  | false, .localString off =>
    if home.source.cu.header.id.space = .dwo then .error (.unsupported "direct split string")
    else (Info.stringAt home.image.sections ⟨.str, off⟩).mapError .info
  | false, .supplementary off =>
    if home.source.cu.header.id.space = .dwo then .error (.unsupported "supplementary split string")
    else peerText peer off
  | true, .localString off => peerText peer off
  | true, _ => .error (.unsupported "supplementary string context")

end Silmaril.Dwarf.Macros
