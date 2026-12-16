module

public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Defs

/-!
# Bulk dialect for Neel Krishnaswami's LambdaSSA

Flat 64-bit addresses and counts, signed 32-bit fill operands. The primitive
vocabulary is indexed by the same mask as the Sail API. Base instructions
may use any compatible dialect on the same bitvector values and state.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Bulk.SSA

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA
open Silmaril.Sail.BitVec (Atom Width readWord)

variable {m : Mask} {Φ T E S : Type} {I : Interface.{0, 0}}

abbrev Prim (m : Mask) := {k : Kind // m.has k = true}

def word : Width := ⟨64, by omega⟩

def middle : Kind → Width
  | .memset => ⟨32, by omega⟩
  | _ => word

def signature (k : Kind) : Ty Width :=
  .product (.base word) (.product (.base (middle k)) (.base word))

@[instance_reducible] def typing (base : HasTy Φ (Ty Width)) (m : Mask) :
    HasTy (Φ ⊕ Prim m) (Ty Width) where
  src := Sum.elim base.src (fun k => signature k.val)
  trg := Sum.elim base.trg (fun _ => .base word)

def operand (k : Kind) (v : BitVec (middle k).val) : Op :=
  match k with
  | .memset => .memset v.toInt
  | .memcpy => .memcpy v.toNat
  | .memmove => .memmove v.toNat

def request (k : Prim m) (d : BitVec 64) (v : BitVec (middle k.val).val) (n : BitVec 64) :
    (api m).Cmd :=
  ⟨⟨d.toNat, operand k.val v, n.toNat⟩, by
    rcases k with ⟨k, h⟩
    cases k <;> exact h⟩

def args (k : Kind) (d : BitVec 64) (v : BitVec (middle k).val) (n : BitVec 64) : Value Atom :=
  .pair (.atom ⟨word, d⟩) (.pair (.atom ⟨middle k, v⟩) (.atom ⟨word, n⟩))

def decode (k : Prim m) : Value Atom → Option (api m).Cmd
  | .pair dst (.pair val count) => do
    let d ← readWord word dst
    let v ← readWord (middle k.val) val
    let n ← readWord word count
    return request k d v n
  | _ => none

def result (d : Nat) : Value Atom := .atom ⟨word, BitVec.ofNat 64 d⟩

abbrev Instr (Φ S : Type) := Φ → Value Atom → S → Value Atom → S → Prop

/-- Normal continuation requires a successful reply. Faults and errors
remain available in the underlying observation, without an SSA result. -/
def instr (X : Model I T E m) (t : T) (base : Instr Φ X.base.State) :
    Instr (Φ ⊕ Prim m) X.base.State
  | .inl f => base f
  | .inr k => fun a s v u => ∃ c e,
      decode k a = some c ∧ X.extra t c (.ok c.val.dst) e s u ∧ v = result c.val.dst

/-- Apply the primitive to three de Bruijn variables in C argument order. -/
def lower (k : Prim m) (dst val count : Nat) : Tm (Φ ⊕ Prim m) :=
  .op (.inr k) (.pair (.var dst) (.pair (.var val) (.var count)))

end Silmaril.Machine.MemInterface.V2.Sail.Bulk.SSA
