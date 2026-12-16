module

public import Silmaril.Machine.CallingConvention
public import Silmaril.Logic.Hoare.Function.Contracts

/-!
# Integer procedure boundaries over a backend-independent machine view

Addresses are mathematical naturals. The backend supplies its word to
address conversion and a fallible memory decoder for stack links.
-/

@[expose] public section

namespace Silmaril.Machine.CallingConvention.Hoare

open Silmaril.Logic.Hoare.Function (Representation)

universe u v w x y
variable {S : Type u} {R : Type v} {W : Type w} {B : Type x} {E : Type y}

/-- A backend supplies the reads. An absent cell or link can be
distinguished from a successfully decoded zero. -/
structure View (S : Type u) (R : Type v) (W : Type w) (B : Type x) where
  reg : S → R → W
  address : W → Nat
  pc : S → Nat
  mem : S → Nat → Option B
  loadLink : (Nat → Option B) → Nat → Option Nat

variable (cc : CallingConvention R) (v : View S R W B)

def sp (s : S) := v.address (v.reg s cc.stackPointer)

/-- Capture the link on entry. Reading the final link instead could
validate a callee that overwrites it and jumps to the new address. -/
def returnPC (s : S) : Option Nat :=
  match cc.returnAddress with
  | .inRegister r => some (v.address (v.reg s r))
  | .onStack n => v.loadLink (v.mem s) (sp cc v s + n)

/-- Additional permitted clobbers and writes depend on the saved
entry state. Escapes have their own protocol, e.g. stack unwinding. -/
structure Policy (S : Type u) (R : Type v) (E : Type y) where
  frameBytes : S → Nat
  clobber : S → R → Prop
  write : S → Nat → Prop
  escape : S → E → Prop

variable (p : Policy S R E)

def writable (s : S) (n : Nat) : Prop :=
  p.write s n ∨ (cc.frameFloor (sp cc v s) (p.frameBytes s) ≤ n ∧ n < sp cc v s)

def volatileReg (s : S) (r : R) : Prop :=
  r = cc.stackPointer ∨ r ∈ cc.intRetRegs ∨ p.clobber s r

/-- Equality outside the write footprint is an endpoint property.
Callee-saved obligations override even an explicit clobber permission. -/
structure Frame (s t : S) : Prop where
  saved : cc.Preserved (v.reg s) (v.reg t)
  registers : ∀ r, ¬volatileReg cc p s r → v.reg t r = v.reg s r
  memory : ∀ n, ¬writable cc v p s n → v.mem t n = v.mem s n

/-- The interface covers the integer register arguments in convention
order. Keep the machine state at the call boundary as a ghost. -/
structure Input (cc : CallingConvention R) (S : Type u) (W : Type w) where
  args : Fin cc.intArgRegs.length → W
  before : S

structure Result (cc : CallingConvention R) (W : Type w) (B : Type x) where
  values : Fin cc.intRetRegs.length → W
  memory : Nat → Option B

def input (s : S) : Input cc S W := ⟨fun i => v.reg s (cc.intArgRegs.get i), s⟩

def result (t : S) : Result cc W B := ⟨fun i => v.reg t (cc.intRetRegs.get i), v.mem t⟩

structure Entry (g : Input cc S W) (s : S) : Prop where
  snapshot : g = input cc v s
  positive : 0 < cc.stackAlign
  entryAlign : cc.EntryAligned (sp cc v s)
  callerAlign : cc.CallAligned (sp cc v s + cc.linkSize)
  fits : cc.frameExtent (p.frameBytes s) ≤ sp cc v s
  link : ∃ addr, returnPC cc v s = some addr

structure Return (s t : S) : Prop where
  control : returnPC cc v s = some (v.pc t)
  stack : sp cc v t = sp cc v s + cc.linkSize
  frame : Frame cc v p s t

/-- An exception row can be instantiated with a dependent sum of
labels and payloads. It bypasses the normal-return checks. -/
def representation : Representation (Input cc S W) (Result cc W B ⊕ E) S (S ⊕ E) where
  entry := Entry cc v p
  decode _ s z out :=
    match z with
    | .inl t => Return cc v p s t ∧ out = .inl (result cc v t)
    | .inr e => p.escape s e ∧ out = .inr e

end Silmaril.Machine.CallingConvention.Hoare
