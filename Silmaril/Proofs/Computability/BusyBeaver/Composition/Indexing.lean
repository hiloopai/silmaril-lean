module

public import Silmaril.Computability.BusyBeaver.Composition.Compiler.Defs
import Silmaril.Computability.BusyBeaver.Thms

public section

namespace Silmaril.Computability.BusyBeaver.Composition.Compiler.Proofs

open Turing

variable {Q A : Type} [Inhabited Q] [Inhabited A] [DecidableEq Q] [DecidableEq A]

private theorem decode_mem {X : Type} [Inhabited X] (xs : List X)
    (i : Fin (xs.length + 1)) : decode xs i ∈ default :: xs := List.get_mem _ _

theorem decode_encode {X : Type} [Inhabited X] [DecidableEq X] (xs : List X)
    (x : X) (h : x ∈ default :: xs) : decode xs (encode xs x) = x := by
  have hi : (default :: xs).idxOf x < xs.length + 1 := List.idxOf_lt_length_iff.mpr h
  rw [encode, dite_eq_left hi]
  exact List.getElem_idxOf hi

variable (m : Machine Q A) (states : List Q) (symbols : List A)
variable (hs : ∀ q a (i : Instruction Q A), q ∈ default :: states →
  m.transition q a = some i → i.target ∈ default :: states)
variable (ha : ∀ a, a ∈ default :: symbols)

include hs ha

private theorem indexed_step (c : Config (Fin (states.length + 1)) (Fin (symbols.length + 1))) :
    ((indexedMachine m states symbols).step c).map (decodeConfig states symbols) =
      m.step (decodeConfig states symbols c) := by
  have hhead : (decodeConfig states symbols c).tape.head = decode symbols c.tape.head := rfl
  have hstate : (decodeConfig states symbols c).state = decode states c.state := rfl
  have hpos : (decodeConfig states symbols c).head = c.head := rfl
  unfold Machine.step
  rw [hstate, hhead, hpos]
  simp only [indexedMachine]
  rcases ht : m.transition (decode states c.state) (decode symbols c.tape.head) with _ | i
  · rfl
  have hq := decode_encode states i.target (hs _ _ _ (decode_mem states c.state) ht)
  have hw := decode_encode symbols i.write (ha i.write)
  simp only [Option.map_some, decodeConfig, Tape.map_move, Tape.map_write, hq]
  rw [hw]

theorem indexed_runFrom (fuel : Nat)
    (c : Config (Fin (states.length + 1)) (Fin (symbols.length + 1))) :
    ((indexedMachine m states symbols).runFrom fuel c).map (decodeConfig states symbols) =
      m.runFrom fuel (decodeConfig states symbols c) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [Machine.runFrom_succ_last, Machine.runFrom_succ_last, ← ih]
    cases h : (indexedMachine m states symbols).runFrom fuel c with
    | none => rfl
    | some next => exact indexed_step m states symbols hs ha next

theorem indexed_firstHaltFrom (fuel : Nat)
    (c : Config (Fin (states.length + 1)) (Fin (symbols.length + 1))) :
    (indexedMachine m states symbols).FirstHaltFrom c fuel ↔
      m.FirstHaltFrom (decodeConfig states symbols c) fuel := by
  have hr (n : Nat) : (indexedMachine m states symbols).runFrom n c = none ↔
      m.runFrom n (decodeConfig states symbols c) = none := by
    rw [← indexed_runFrom m states symbols hs ha n c]
    cases (indexedMachine m states symbols).runFrom n c <;> simp
  simp only [Machine.firstHaltFrom_iff_first_none, ne_eq, hr]

theorem indexed_firstHalt (fuel : Nat) :
    (indexed m states symbols).machine.FirstHalt fuel ↔ m.FirstHalt fuel :=
  indexed_firstHaltFrom m states symbols hs ha fuel Machine.initial

end Silmaril.Computability.BusyBeaver.Composition.Compiler.Proofs
