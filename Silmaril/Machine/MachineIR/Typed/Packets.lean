module

public import Silmaril.Machine.MachineIR.Typed.Defs
public import Silmaril.SSA.SimpleProfiles.Nominal.Packets

/-! Bind erased SysV arguments to typed SQLite entries. Use the same
allocation snapshot for reconstruction, dynamic views and field accesses. -/

@[expose] public section
namespace Silmaril.Machine.MachineIR.Typed

open Silmaril.SSA.SQLite.CallsABI.Nominal
open Silmaril.SSA.SimpleProfiles.Nominal (lengthSpec endpoint sizeOut mutex)
open Silmaril.X86 (Word Reg)

/-- The final two flags demand whole-object read and write permission.
The journal read needs only the field permission in `access`. -/
def Leaf.bindings : Leaf → List (Reg × PtrSpec)
  | .version => []
  | .length => [(.rdi, lengthSpec)]
  | .size => [(.rdi, ⟨file.name, 0, file.extent, false, false, false⟩),
              (.rsi, ⟨sizeOut.ptr.tag, 0, sizeOut.extent, false, false, true⟩)]
  | .enter => [(.rdi, ⟨mutex.parent.tag, 0, mutex.outer, false, true, true⟩)]

/-- Only two additional interpretations of RDI are possible. The context
must justify the new effective type. The journal also needs downcast authority. -/
def Leaf.projected : Leaf → Option PtrSpec
  | .size => some ⟨endpoint.ptr.tag, 0, endpoint.extent, false, false, false⟩
  | .enter => some ⟨mutex.child.tag, 0, mutex.inner, false, true, true⟩
  | _ => none

structure Snapshot where
  ctx : PtrContext Nat
  packets : Reg → Option (DataPtr Nat "void")
  asJournal : Location Nat → Bool

/-- Propose a descriptor and an erased packet together. The shared
profile check validates the tag, bits, live span and permissions. -/
def Snapshot.view? (u : Snapshot) (f : Leaf) (tag : String) : Option (PtrSpec × DataPtr Nat "void") := do
  if let some (r, spec) := f.bindings.find? (fun a => a.2.tag == tag) then
    return (spec, ← u.packets r)
  let spec ← f.projected
  guard (spec.tag == tag)
  let p ← u.packets .rdi
  return (spec, { p with metadata := spec })

/-- Identities are supplied in register packets. Use the shared checker
for original and projected objects. Keep the original layouts. -/
def Snapshot.objects (u : Snapshot) (f : Leaf) (d : Dialect) : Objects where
  os := Silmaril.SSA.SimpleProfiles.Nominal.Objects.fromPackets ⟨d.body, d.layouts, []⟩ u.ctx
    (fun tag _ => (u.view? f tag).map Prod.fst) (fun tag _ => (u.view? f tag).map Prod.snd)
  space r := ((u.packets r).map (·.metadata.space)).getD 0
  origin r := ((u.packets r).bind (·.origin)).map (fun x => (x.allocation, x.offset))
  asJournal := u.asJournal
  read := u.ctx.readable 0
  write := u.ctx.writable 0

/-- The length comparison uses a local predicate. Each reconstructed
packet must agree with its register and the *original* descriptor. -/
def Snapshot.matches (u : Snapshot) (f : Leaf) (d : Dialect) (s : State) : Prop :=
  (f = .length → d.allows .typed .i1 = true) ∧
    f.bindings.all (fun a => (u.packets a.1).any fun p =>
      p.bits == s.cpu.core.read a.1 && (reconstruct? d u.ctx a.2 p).isSome) = true

instance (u : Snapshot) (f : Leaf) (d : Dialect) (s : State) : Decidable (u.matches f d s) := by
  unfold Snapshot.matches
  infer_instance

/-- Success supplies the same entry used by the machine rewrites.
The source body and descriptors must survive as metadata in the void view. -/
def fromVoid? (f : Leaf) (d : Dialect) (s : State) (u : Snapshot) :
    Option { _e : Entry f d.body d.layouts s (u.objects f d) // u.matches f d s } :=
  if h : u.matches f d s then
    (recover? f d.body d.layouts s (u.objects f d)).map fun e => ⟨e, h⟩
  else none

end Silmaril.Machine.MachineIR.Typed
