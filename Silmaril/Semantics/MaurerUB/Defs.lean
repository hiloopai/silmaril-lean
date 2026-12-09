module

public import Silmaril.Semantics.MaurerMachine.Defs
public import Silmaril.Semantics.MaurerWP.Footprint.Defs

/-! Deterministic Maurer operations with input-dependent undefined behavior.
Operation identities persist even when two partial functions coincide. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerUB

universe u

/-- A partial four-tuple with an indexed family of operations.
The memory axioms are unchanged. No total completion is required. -/
structure Computer where
  M : Type u
  B : Type u
  S : Set (M → B)
  Op : Type u
  step : MaurerWP.Model Op ↥S
  base_nontrivial : Nontrivial B
  splice : ∀ s t : ↥S, ∀ v : M → B, (∀ m, v m = s.val m ∨ v m = t.val m) → v ∈ S
  finiteDiff : ∀ s t : ↥S, {m | s.val m ≠ t.val m}.Finite

namespace Computer

variable (C : Computer.{u})

abbrev State := ↥C.S

/-- The extensional set of partial operations. Taking the image forgets multiplicity. -/
def O : Set (C.State → Option C.State) := Set.range C.step

/-- Use an extensional set of partial functions as its own alphabet. -/
def ofOperations (O : Set (C.State → Option C.State)) : Computer.{u} :=
  { C with Op := ↥O, step := Subtype.val }

def run := MaurerWP.run C.step

@[implicit_reducible] def withStep (m : MaurerWP.Model C.Op C.State) : Computer.{u} :=
  { C with step := m }

noncomputable def restrict (keep : C.Op → C.State → Prop) : Computer.{u} :=
  C.withStep (MaurerWP.restrict C.step keep)

noncomputable def mask (enabled : C.Op → Prop) : Computer.{u} :=
  C.restrict (fun o _ => enabled o)

/-- Embed a total computer. Operation identities are the original extensional operations. -/
def total (T : MaurerMachine.Computer.{u}) : Computer.{u} where
  M := T.M
  B := T.B
  S := T.S
  Op := T.Op
  step := MaurerWP.total T.step
  base_nontrivial := T.base_nontrivial
  splice := T.splice
  finiteDiff := T.finiteDiff

end Computer

/-- A partial six-tuple with the same Boolean cell invariant as the total machine. -/
structure Machine where
  computer : Computer.{u}
  memory_nonempty : Nonempty computer.M
  A : Type u
  interp : A → computer.Op × computer.M
  encode : Bool → computer.B
  encode_injective : Function.Injective encode
  reply_valid : ∀ a (s : computer.State), ∃ b, s.val (interp a).2 = encode b

namespace Machine

variable (H : Machine.{u})

abbrev State := H.computer.State

def op (a : H.A) : H.computer.Op := (H.interp a).1
def cell (a : H.A) : H.computer.M := (H.interp a).2

def step (a : H.A) : H.State → Option H.State := H.computer.step (H.op a)

def run := MaurerWP.run H.step

/-- Read a Boolean in the given state. Execution supplies the post-state. -/
noncomputable def read (a : H.A) (t : H.State) : Bool := (H.reply_valid a t).choose

noncomputable def reply (a : H.A) (s : H.State) : Option Bool :=
  (H.step a s).map (H.read a)

def replyDecide [DecidableEq H.computer.B] (a : H.A) (s : H.State) : Option Bool :=
  (H.step a s).map fun t => decide (t.val (H.cell a) = H.encode true)

/-- Strict observation of the entire reply list. UB discards the finite prefix. -/
noncomputable def replies : List H.A → H.State → Option (List Bool)
  | [], _ => some []
  | a :: w, s => (H.step a s).bind fun t => (replies w t).map (H.read a t :: ·)

/-- Replace operation semantics while retaining every name and reply location. -/
@[implicit_reducible] def withStep (m : MaurerWP.Model H.computer.Op H.State) : Machine.{u} :=
  { H with computer := H.computer.withStep m }

noncomputable def restrict (keep : H.computer.Op → H.State → Prop) : Machine.{u} :=
  H.withStep (MaurerWP.restrict H.computer.step keep)

noncomputable def mask (enabled : H.computer.Op → Prop) : Machine.{u} :=
  H.restrict (fun o _ => enabled o)

def total (T : MaurerMachine.Machine.{u}) : Machine.{u} where
  computer := Computer.total T.computer
  memory_nonempty := T.memory_nonempty
  A := T.A
  interp := T.interp
  encode := T.encode
  encode_injective := T.encode_injective
  reply_valid := T.reply_valid

end Machine
end Silmaril.Semantics.MaurerUB
