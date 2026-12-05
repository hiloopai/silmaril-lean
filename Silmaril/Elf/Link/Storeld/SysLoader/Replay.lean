module

public import Silmaril.Elf.Link.Storeld.SysLoader.Defs

/-! Pointwise symbolic replay of loader memory effects. It takes an initial
observation as an input, so certificates can check an image independently
of the bytes and permissions held by the caller. -/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.SysLoader

open Silmaril.Process (Access Permissions addressLimit)
open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines (MemoryEffectFrame)

def inside (base len addr : Nat) : Bool := decide (base ≤ addr ∧ addr < base + len)

def overwriteAt {α : Type} (a n addr : Nat) (value old : α) : α :=
  if inside a n addr then value else old

def byteEffect (e : SyscallEffect) (addr : Nat) (prior : Option Byte) : Option Byte :=
  let unmapped := e.unmaps.foldl (fun b u => overwriteAt u.1.toNat u.2.toNat addr none b) prior
  let zeroed := e.zeros.foldl (fun b z => overwriteAt z.1.toNat z.2.toNat addr (some 0) b) unmapped
  e.writes.foldl
    (fun b w => overwriteAt w.1.toNat w.2.length addr w.2[addr - w.1.toNat]? b) zeroed

def permissionsEffect (e : SyscallEffect) (access : Access) (addr : Nat) (prior : Bool) : Bool :=
  let unmapped := e.unmaps.foldl (fun b u => overwriteAt u.1.toNat u.2.toNat addr false b) prior
  let zeroed := e.zeros.foldl (fun b z =>
    overwriteAt z.1.toNat z.2.toNat addr (access != .execute) b) unmapped
  e.protects.foldl (fun b p => overwriteAt p.addr.toNat p.len.toNat addr
    ((⟨p.read, p.write, p.exec⟩ : Permissions).allows access) b) zeroed

/-- The effects used here are non-wrapping and contain no memory-to-memory copy. -/
structure LinearEffect (effect : SyscallEffect) : Prop where
  unmaps : ∀ u ∈ effect.unmaps, u.1.toNat + u.2.toNat ≤ addressLimit
  zeros : ∀ z ∈ effect.zeros, z.1.toNat + z.2.toNat ≤ addressLimit
  writes : ∀ w ∈ effect.writes, w.1.toNat + w.2.length ≤ addressLimit
  copies : effect.copies = []

def bytesAt (trace : List SyscallEffect) (addr : Nat) (prior : Option Byte) : Option Byte :=
  trace.foldl (fun b e => byteEffect e addr b) prior

def permissionsAt (trace : List SyscallEffect) (access : Access) (addr : Nat) (prior : Bool) : Bool :=
  trace.foldl (fun b e => permissionsEffect e access addr b) prior

/-- A trace certificate checks the winning byte write and permission change at
each observed load byte and slot. Initial observations are universally quantified. -/
structure ImageEffects (c : Closure) (trace : List SyscallEffect) : Prop where
  permissions : ∀ i p, p ∈ (c.node i).image.loads → ∀ v, p.vaddr ≤ v → v < p.vaddr + p.memsz →
    ∀ prior : Bool, let a := (c.node i).base.toNat + v
    permissionsAt trace .read a prior = true ∧
    permissionsAt trace .write a prior = (c.node i).image.writable p v ∧
    permissionsAt trace .execute a prior = (p.flags == 5)
  code : ∀ i p, p ∈ (c.node i).image.loads → p.flags = 5 → ∀ v,
    p.vaddr ≤ v → v < p.vaddr + p.memsz → ∀ prior : Option Byte,
    bytesAt trace ((c.node i).base.toNat + v) prior = some (fileByte (c.node i).file p v)
  data : ∀ i p, p ∈ (c.node i).image.loads → ∀ v, p.vaddr ≤ v → v < p.vaddr + p.memsz →
    ((p.flags = 6 ∧ (c.node i).image.inRelro v = true ∧ ¬ (c.node i).image.inSlots v) ∨
      (c.node i).image.writable p v = true) →
    ∀ prior : Option Byte, bytesAt trace ((c.node i).base.toNat + v) prior =
      some (relocatedByte (c.node i).file (c.node i).image (c.node i).base p v)
  slots : ∀ i slot j, c.resolve i slot = some j →
    (c.slotAddress i slot).toNat + 8 ≤ addressLimit ∧
    ∀ k, k < 8 → let a := (c.slotAddress i slot).toNat + k
    c.InSpan i a ∧
    (∀ prior : Bool, permissionsAt trace .read a prior = true ∧
      permissionsAt trace .write a prior = false) ∧
    (∀ prior : Option Byte, bytesAt trace a prior =
      (Silmaril.X86.Ext.leBytes (c.node j).base 8)[k]?)

/-- Scan the loaded byte ranges and resolved slots. Byte checks start with no
backing, so a successful byte check must be covered by a write in the trace. -/
def checkImageEffects (c : Closure) (trace : List SyscallEffect) : Bool :=
  (List.finRange c.nodes.size).all fun i =>
    let node := c.node i
    let im := node.image
    (im.loads.all fun p =>
      (List.range p.memsz).all fun offset =>
        let v := p.vaddr + offset
        let addr := node.base.toNat + v
        ([false, true] : List Bool).all (fun prior =>
          permissionsAt trace .read addr prior &&
          (permissionsAt trace .write addr prior == im.writable p v) &&
          (permissionsAt trace .execute addr prior == (p.flags == 5))) &&
        (if p.flags == 5 then bytesAt trace addr none == some (fileByte node.file p v) else true) &&
        (if p.flags == 6 && im.inRelro v &&
            !(inside (im.slotAddr 0) (8 * im.header.nrefs) v) || im.writable p v then
          bytesAt trace addr none == some (relocatedByte node.file im node.base p v) else true)) &&
    ((List.range node.targets.length).all fun slot =>
      match c.resolve i slot with
      | none => true
      | some j =>
        let base := (c.slotAddress i slot).toNat
        decide (base + 8 ≤ addressLimit) &&
        (List.range 8).all fun k =>
          let addr := base + k
          let expected := (Silmaril.X86.Ext.leBytes (c.node j).base 8)[k]?
          inside node.base.toNat im.maxEnd addr &&
          ([false, true] : List Bool).all (fun prior =>
            permissionsAt trace .read addr prior && !permissionsAt trace .write addr prior) &&
          (expected.isSome && bytesAt trace addr none == expected))

/-- Linear effects and a caller-selected protected footprint, such as the
entry stack. A stat buffer or temporary mapping must be outside that footprint. -/
structure TraceCertificate (c : Closure) (trace : List SyscallEffect) (keep : Nat → Prop) : Prop where
  linear : ∀ e ∈ trace, LinearEffect e
  frame : ∀ e ∈ trace, ∀ a, keep a → MemoryEffectFrame e a
  image : ImageEffects c trace

end Silmaril.Elf.Link.Storeld.SysLoader
