module

public import Silmaril.Computability.CappedSpace.NativeController.Defs

@[expose] public section

namespace Silmaril.Proofs.Computability.CappedSpace.NativeController

open Silmaril.Computability
open Silmaril.Computability.CappedSpace
open Silmaril.Computability.CappedSpace.NativeController
open Silmaril.Semantics.Operational (StepsN)

abbrev Cfg := TapeWindow.Config physicalWindow State Cell
abbrev Word := Fin 16

def cells (a b : Bool) (word : Word) : Vector Cell physicalWindow.width :=
  #v[(.lower, false), (.bit (word.val.testBit 0), a), (.bit (word.val.testBit 1), b),
    (.bit (word.val.testBit 2), false), (.bit (word.val.testBit 3), false), (.upper, false)]

def simulated (q p a b : Bool) : TapeWindow.Config simulationWindow Bool Bool :=
  ⟨q, if p then ⟨1, by decide⟩ else ⟨0, by decide⟩, #v[a, b]⟩

def ready (q p a b : Bool) (word : Word) : Cfg :=
  ⟨.ready q p, if p then ⟨2, by decide⟩ else ⟨1, by decide⟩, cells a b word⟩

def stopped (accept p a b : Bool) (word : Word) : Cfg :=
  ⟨.halted accept, if p then ⟨1, by decide⟩ else ⟨0, by decide⟩, cells a b word⟩

def blockStart (p a b write target : Bool) (word : Word) : Cfg :=
  let pending : Pending := ⟨p, write, target⟩
  ⟨if p then .counter .borrow pending else .enter pending,
    if p then ⟨1, by decide⟩ else ⟨0, by decide⟩, cells a b word⟩

def pred (word : Word) : Word := ⟨word.val - 1, by have := word.isLt; omega⟩

def nextReady (p a b write target : Bool) (word : Word) : Cfg :=
  ready target (!p) (if p then a else write) (if p then write else b) (pred word)

def blockResult (p a b write target : Bool) (word : Word) : Cfg :=
  if word.val = 0 then stopped false false a b word else nextReady p a b write target word

def Edge (m : BusyBeaver.Machine State Cell) (c d : Cfg) : Prop :=
  TapeWindow.step physicalWindow m c = some (some d)

/-- Proof-only bounded executor over the window adapter. The native table
does not call this function. -/
private def block : Nat → Cfg → Option Cfg
  | 0, c => if (TapeWindow.step physicalWindow kernel c).isNone then some c else none
  | n + 1, c =>
    match TapeWindow.step physicalWindow kernel c with
    | none => some c
    | some none => none
    | some (some d) => block n d

private def parts (c : Cfg) : State × Fin physicalWindow.width × Vector Cell physicalWindow.width :=
  (c.state, c.head, c.cells)

private theorem parts_inj : Function.Injective parts := by
  intro ⟨q, h, t⟩ ⟨q', h', t'⟩ same
  simp only [parts, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  rfl

private instance : DecidableEq Cfg := fun a b =>
  decidable_of_iff (parts a = parts b) ⟨fun h => parts_inj h, congrArg parts⟩

private def casesOf (word : Word) : Bool :=
  [false, true].all fun p =>
  [false, true].all fun a =>
  [false, true].all fun b =>
  [false, true].all fun write =>
  [false, true].all fun target =>
    decide (block 13 (blockStart p a b write target word) = some (blockResult p a b write target word))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked : (List.finRange 16).all casesOf = true := by decide

private theorem bool_mem (b : Bool) : b ∈ [false, true] := by cases b <;> decide

private theorem block_checked (p a b write target : Bool) (word : Word) :
    block 13 (blockStart p a b write target word) = some (blockResult p a b write target word) := by
  have wordCase := List.all_eq_true.mp checked word (List.mem_finRange word)
  have pCase := List.all_eq_true.mp wordCase p (bool_mem p)
  have aCase := List.all_eq_true.mp pCase a (bool_mem a)
  have bCase := List.all_eq_true.mp aCase b (bool_mem b)
  have writeCase := List.all_eq_true.mp bCase write (bool_mem write)
  exact of_decide_eq_true (List.all_eq_true.mp writeCase target (bool_mem target))

private theorem kernel_edge (m : Simulator) (accept : Bool → Bool) {c d : Cfg}
    (h : Edge kernel c d) : Edge (machine m accept) c d := by
  cases state : c.state <;> simp [Edge, TapeWindow.step, kernel, machine, state] at h ⊢ <;> exact h

private theorem block_path (m : Simulator) (accept : Bool → Bool) {n : Nat} {c d : Cfg}
    (h : block n c = some d) : ∃ steps, StepsN (Edge (machine m accept)) steps c d := by
  induction n generalizing c with
  | zero =>
    simp only [block] at h
    split at h
    · cases Option.some.inj h
      exact ⟨0, .nil _⟩
    · contradiction
  | succ n ih =>
    cases edge : TapeWindow.step physicalWindow kernel c with
    | none =>
      simp only [block, edge] at h
      cases Option.some.inj h
      exact ⟨0, .nil _⟩
    | some next =>
      cases next with
      | none => simp [block, edge] at h
      | some target =>
        obtain ⟨steps, tail⟩ := ih (by simpa only [block, edge] using h)
        exact ⟨steps + 1, .cons (kernel_edge m accept edge) tail⟩

theorem native_block (m : Simulator) (accept : Bool → Bool) (p a b write target : Bool) (word : Word) :
    ∃ steps, StepsN (Edge (machine m accept)) steps (blockStart p a b write target word)
      (blockResult p a b write target word) :=
  block_path m accept (block_checked p a b write target word)

end Silmaril.Proofs.Computability.CappedSpace.NativeController
