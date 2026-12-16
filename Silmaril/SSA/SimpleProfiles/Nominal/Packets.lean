module

public import Silmaril.SSA.SimpleProfiles.Nominal.SQLite

/-! # Use the CallsABI packet checker at object-dependent instructions -/

@[expose] public section
namespace Silmaril.SSA.SimpleProfiles.Nominal

open SQLite.CallsABI.Nominal (PtrSpec PtrContext DataPtr reconstruct?)

/-- Project a validated packet into the profile's object table. A valid
null has no object. No cell may exceed the validated span. -/
def packetOrigin? (s : Schema) (ctx : PtrContext Nat) (expected : PtrSpec)
    (p : DataPtr Nat "void") : Option Origin := do
  let q ← reconstruct? s.locals ctx expected p
  let x ← q.val.origin
  let block ← ctx.live expected.space x.allocation
  return ⟨expected.tag, expected.space, x, block, expected.extent.size⟩

/-- The expected descriptors come from trusted source metadata, separately
from the packets. Keys index supplied evidence and never generate origins. -/
def Objects.fromPackets (s : Schema) (ctx : PtrContext Nat)
    (spec : String → BitVec 64 → Option PtrSpec)
    (packet : String → BitVec 64 → Option (DataPtr Nat "void")) : Objects where
  live := ctx.live 0
  origin tag addr := do
    let expected ← spec tag addr
    let p ← packet tag addr
    guard (expected.tag == tag && p.bits == addr)
    packetOrigin? s ctx expected p

/-- Require a readable string object if the input is non-null. The
separate byte grants must still authorize the actual field read. -/
def lengthSpec : PtrSpec := ⟨"sqlite3_str", 0, strLayout.extent, true, true, false⟩

def lengthObjects (ctx : PtrContext Nat) (p : DataPtr Nat "void") : Objects :=
  Objects.fromPackets length ctx (fun _ _ => some lengthSpec) (fun _ _ => some p)

/-- Validate the entry packet even on the null branch. -/
def lengthPacket (ctx : PtrContext Nat) (p : DataPtr Nat "void")
    (g : Grants) (h : Heap) : Option (BitVec 32 × Heap) := do
  let q ← reconstruct? length.locals ctx lengthSpec p
  runMemory (lengthObjects ctx p) g (lengthProgram.tree (q.val.bits, ())) h

end Silmaril.SSA.SimpleProfiles.Nominal
