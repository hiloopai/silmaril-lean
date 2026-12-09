module

public import Silmaril.Elf.Link.Storeld.Loader.Defs
public import Silmaril.Elf.Link.Dyn.LibMod.Defs

/-! An isolated certificate uses the code and writable footprint of one image.
It treats imports as total abstract calls, with a demonic continuation over
their permitted outcomes. The closure supplies those calls by stuttering
Open9 execution and keeps the invariant of each framed library. -/

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld

open Silmaril.Elf.Link.Dyn.LibMod (LibModule KeepsR)
open Silmaril.Elf.Link.Dyn.Proc (PState)
open Silmaril.Process (Memory)
open Silmaril.X86
open Silmaril.X86.Link (Blob)
open Silmaril.Machine.Execution (run)

def Image.ExportAt (im : Image) (off : Nat) : Prop :=
  ∃ e ∈ im.exports, off = im.metadata.vaddr + e.offset

def Image.EntryAt (im : Image) (off : Nat) : Prop :=
  im.ExportAt off ∨ (im.header.entry ≠ 0 ∧ off = im.entryOffset)

/-- Project away precisely the input fields clobbered by the dispatch stub.
The callee's result is observed with its full register file. -/
def callInput (s : PState) : PState :=
  { s with m := { s.m with
    core := { s.m.core.write .r11 0 with rip := 0, flags := Ext.undefinedFlags } } }

structure CallContract where
  pre : PState → Prop
  post : PState → PState → Prop

def CallContract.Requires (k : CallContract) (s : PState) : Prop := k.pre (callInput s)
def CallContract.Ensures (k : CallContract) (s t : PState) : Prop := k.post (callInput s) t

/-- The LibModule invariant and locality law are reused. Named libc operations
are replaced by entry contracts indexed by vaddr and import contracts indexed
by (slot, vaddr). No closure or dependency file is a parameter. -/
structure Component (im : Image) (base : Word) where
  lib : LibModule
  own : ∀ s a, lib.own s a ↔ im.owns base a
  exports : Nat → CallContract
  imports : Nat → Nat → CallContract

/-- A local instruction has one concrete Open9 transition. An import has a
continuation for every abstract result that satisfies the call's contract and
preserves the local frame. This is the terminating fragment of a Must proof
with these two forms of transition. -/
inductive Checked {im : Image} {base : Word} (file : Blob) (M : Component im base)
    (scratch : Nat → Prop) (goal : PState → Prop) : PState → Prop where
  | done {s : PState} : goal s → Checked file M scratch goal s
  | step {s t : PState} (off : Nat) :
      im.mapped 5 off 1 → s.m.core.rip = base + BitVec.ofNat 64 off →
      Open9.step s.m = some t.m → t.g = s.g → t.m.core.fsBase = s.m.core.fsBase →
      Memory.WritesWithin s.m.memory t.m.memory (fun a => scratch a ∨ im.owns base a) →
      M.lib.Inv t → Checked file M scratch goal t → Checked file M scratch goal s
  | invoke {s : PState} (stub : Stub) :
      stub.Valid im file → s.m.core.rip = base + BitVec.ofNat 64 stub.offset →
      (M.imports stub.imported.slot stub.imported.offset).Requires s →
      (∀ t, (M.imports stub.imported.slot stub.imported.offset).Ensures s t →
        t.g = s.g → t.m.core.fsBase = s.m.core.fsBase →
        KeepsR (M.lib.own s) s.m.memory t.m.memory → M.lib.Inv t →
        im.Resident file base t.m.memory → Checked file M scratch goal t) →
      Checked file M scratch goal s

def Component.Verified {im : Image} {base : Word} (M : Component im base)
    (file : Blob) (scratch : Nat → Prop) : Prop :=
  ∀ off, im.EntryAt off → ∀ s, s.m.core.rip = base + BitVec.ofNat 64 off →
    im.Resident file base s.m.memory → M.lib.Inv s → (M.exports off).Requires s →
    Checked file M scratch ((M.exports off).Ensures s) s

abbrev Closure.Components (c : Closure) :=
  (i : c.Index) → Component (c.node i).image (c.node i).base

/-- A closure's import table must agree with the earlier node and with the
callee's export vaddr. Export records themselves are header-relative. -/
def Closure.Matches (c : Closure) (M : c.Components) : Prop :=
  ∀ i imp, imp ∈ (c.node i).image.imports →
    ∃ j, c.resolve i imp.slot = some j ∧ j.val < i.val ∧
      (c.node j).image.ExportAt imp.offset ∧ (M i).imports imp.slot imp.offset = (M j).exports imp.offset

def Closure.ScratchApart (c : Closure) (scratch : Nat → Prop) : Prop :=
  ∀ a, scratch a → ∀ i, ¬ c.InSpan i a

def Closure.Through (c : Closure) (scratch : Nat → Prop) (i : c.Index) (a : Nat) : Prop :=
  scratch a ∨ ∃ j : c.Index, j.val ≤ i.val ∧ (c.node j).image.owns (c.node j).base a

def Closure.Invariants (c : Closure) (M : c.Components) (s : PState) : Prop :=
  ∀ i, (M i).lib.Inv s

def emptyModule : LibModule where
  own := fun _ _ => False
  Inv := fun _ => True
  local_ := fun _ _ _ _ _ _ => ⟨True.intro, rfl⟩
  fns := []

/-- The separating conjunction in topological order. Offsets select contracts
through the indexed family even when different objects use the same names. -/
def Closure.separation (c : Closure) (M : c.Components) : LibModule :=
  (List.ofFn fun i => (M i).lib).foldr LibModule.sep emptyModule

/-- Concrete termination, preserving resident images and all invariants. The
footprint includes earlier images to allow stateful transitive imports. -/
def Closure.Runs (c : Closure) (M : c.Components) (scratch : Nat → Prop) (i : c.Index)
    (s : PState) (goal : PState → Prop) : Prop :=
  ∃ n t, run Open9.step n s.m = some t.m ∧ goal t ∧ StoreldResident c t.m ∧ c.Invariants M t ∧
    Memory.WritesWithin s.m.memory t.m.memory (c.Through scratch i) ∧
    t.g = s.g ∧ t.m.core.fsBase = s.m.core.fsBase

end Silmaril.Elf.Link.Storeld
