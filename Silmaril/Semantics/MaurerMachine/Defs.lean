module

public import Mathlib.Data.Set.Finite.Basic

/-! Maurer computers and the named Boolean-reply interface of Bergstra and
Middelburg [2008, §3](https://arxiv.org/abs/0711.0838v2). -/

@[expose] public section

namespace Silmaril.Semantics.MaurerMachine

universe u

/-- A four-tuple with admissible memories and extensional operations.
Finite variability constrains *pairs of states*, even on infinite memory. -/
structure Computer where
  M : Type u
  B : Type u
  S : Set (M → B)
  O : Set (↥S → ↥S)
  base_nontrivial : Nontrivial B
  splice : ∀ s t : ↥S, ∀ v : M → B, (∀ m, v m = s.val m ∨ v m = t.val m) → v ∈ S
  finiteDiff : ∀ s t : ↥S, {m | s.val m ≠ t.val m}.Finite

/-- Execute a finite word in list order. -/
def Word.run {X L : Type u} (step : L → X → X) (w : List L) (s : X) : X :=
  w.foldl (fun x l => step l x) s

namespace Computer

variable (C : Computer.{u})

abbrev State := ↥C.S
abbrev Op := ↥C.O

def step (o : C.Op) (s : C.State) : C.State := o.val s

def run (w : List C.Op) (s : C.State) : C.State := Word.run C.step w s

def Agree (I : Set C.M) (s t : C.State) : Prop := ∀ m ∈ I, s.val m = t.val m

/-- Cells changed on at least one admissible input. -/
def outputRegion (f : C.State → C.State) : Set C.M :=
  {m | ∃ s, (f s).val m ≠ s.val m}

/-- Single-cell variations that can affect an observation. -/
def support {Y : Type*} (g : C.State → Y) : Set C.M :=
  {m | ∃ s t, (∀ x, x ≠ m → s.val x = t.val x) ∧ g s ≠ g t}

/-- Only changes observable in the output region count as input dependencies. -/
def inputRegion (f : C.State → C.State) : Set C.M :=
  {m | ∃ s t, (∀ x, x ≠ m → s.val x = t.val x) ∧
    ∃ y ∈ C.outputRegion f, (f s).val y ≠ (f t).val y}

end Computer

/-- A six-tuple. The embedding names the two distinguished values of the
base set. Several actions can name the same operation, or even the same pair. -/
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

def step (a : H.A) (s : H.State) : H.State := H.computer.step (H.op a) s

/-- Boolean readout in the state *after* executing the action. -/
noncomputable def reply (a : H.A) (s : H.State) : Bool :=
  (H.reply_valid a (H.step a s)).choose

/-- Executable readout for machines with decidable base equality. -/
def replyDecide [DecidableEq H.computer.B] (a : H.A) (s : H.State) : Bool :=
  decide ((H.step a s).val (H.cell a) = H.encode true)

def run (w : List H.A) (s : H.State) : H.State := Word.run H.step w s

noncomputable def replies : List H.A → H.State → List Bool
  | [], _ => []
  | a :: w, s => H.reply a s :: replies w (H.step a s)

end Machine
end Silmaril.Semantics.MaurerMachine
