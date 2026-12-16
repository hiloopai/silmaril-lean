module

public import Silmaril.Compiler.C.MLIRSQLite.Packets.Defs
public import Silmaril.Compiler.C.CLifting.Views.Thms
import Silmaril.Proofs.Compiler.C.MLIRSQLite.Packets.Execute

/-! Transfer the shared C2, LLVM and fetched x86 packet results to
the whole-function MLIR checker. Rejection is preserved as well. -/

public section
namespace Silmaril.Compiler.C.MLIRSQLite.Packets

open CLifting.Views (sizePacket enterPacket)
open Silmaril.SSA.SimpleProfiles
open Silmaril.SSA.SQLite.CallsABI (Model)
open Silmaril.SSA.SQLite.CallsABI.Nominal (PtrContext PtrSpec DataPtr LocalTy View)

/-- All four source tables include the MLIR locals and checked layouts.
Function pointers retain their prototype in the projected view. -/
theorem sources_fit (v : View) :
    SourceFits Nominal.version false (CLifting.Views.query .version) v ∧
    SourceFits Nominal.length true CLifting.Views.length v ∧
    SourceFits Nominal.fileSize false CLifting.Views.size v ∧
    SourceFits Nominal.enter false CLifting.Views.enter v := by cases v <;> decide +kernel

theorem SourceFits.allows {s predicates d v} (ok : SourceFits s predicates d v)
    (t : LocalTy) (ht : { s.locals with allowI1 := predicates }.allows v t) : d.allows v t :=
  Proofs.allows ok t ht

open Silmaril.MLIR.SQLite.Nominal.Functions in
/-- Every intermediate MLIR result in the block belongs to the source
dialect, even if no terminator uses it. -/
theorem SourceFits.bindings {s k predicates d v Γ Δ ts out} (ok : SourceFits s predicates d v)
    (b : MLIR.SQLite.Body (s.opaque k) Γ Δ) (admitted : bodyOK predicates v ts out b) :
    ∀ t ∈ bindings v b, d.allows v t :=
  fun t ht => ok.allows t (bindings_allowed b admitted t ht)

/-- The file downcast is the only entry with different nominal prototypes.
Matching their projections cannot justify that downcast. -/
theorem source_entries :
    Nominal.version.spec.self = (CLifting.Views.query .version).body.self ∧
    Nominal.length.spec.self = CLifting.Views.length.body.self ∧
    Nominal.enter.spec.self = CLifting.Views.enter.body.self ∧
    Nominal.fileSize.spec.self ≠ CLifting.Views.size.body.self :=
  by decide +kernel

/-- Includes all rejected journal casts and out-parameter checks. -/
theorem size_packet (ctx : PtrContext Nat) (file : DataPtr Nat "void") (journal : PtrSpec)
    (out : DataPtr Nat "void") (g : Grants) (h : Heap) :
    sizeVoid ctx file journal out g h = (sizePacket ctx file journal out g h).map encode :=
  Proofs.size_packet ctx file journal out g h

private theorem encoded (r : Option (BitVec 32 × Heap)) (v : BitVec 32 × Heap) :
    r.map encode = some (encode v) ↔ r = some v := by
  cases r with
  | none => simp
  | some x => cases x; cases v; constructor <;> intro eq <;> cases eq <;> rfl

open Silmaril.MLIR.SQLite.Nominal.Functions (lengthVoid length_packet) in
/-- Rewrite the packet result in CLifting.Views.length_fetched. -/
theorem length_return (ctx : PtrContext Nat) (p : DataPtr Nat "void") (g : Grants)
    (h : Heap) (r : BitVec 32 × Heap) :
    lengthVoid ctx p g h = some (encode r) ↔ Nominal.lengthPacket ctx p g h = some r := by
  rw [length_packet]
  exact encoded _ r

/-- Rewrite the packet result in CLifting.Views.size_fetched. -/
theorem size_return (ctx : PtrContext Nat) (file : DataPtr Nat "void") (journal : PtrSpec)
    (out : DataPtr Nat "void") (g : Grants) (h : Heap) (r : BitVec 32 × Heap) :
    sizeVoid ctx file journal out g h = some (encode r) ↔
      sizePacket ctx file journal out g h = some r := by
  rw [size_packet, encoded]

/-- Equality of the entire finite-return relation. No successful
binding, lock acquisition or particular return code is assumed. -/
theorem enter_packet {W E} (ctx : W → PtrContext Nat) (m : Model W E)
    (p : DataPtr Nat "void") (field : PtrSpec) :
    enterVoid ctx m p field = enterPacket ctx m p field :=
  Proofs.enter_packet ctx m p field

end Silmaril.Compiler.C.MLIRSQLite.Packets
