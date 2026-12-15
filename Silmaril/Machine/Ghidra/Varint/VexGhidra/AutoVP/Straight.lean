module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP.Step

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)
namespace PCode
inductive Zip {α β : Type} (p : α → β → Prop) : List α → List β → Prop
  | nil : Zip p [] []
  | cons {a b as bs} : p a b → Zip p as bs → Zip p (a::as) (b::bs)

structure Operand (f : Frame) (a : Node) (v : Value) : Prop where
  width : a.bits = v.1
  value : f.read a = .ok v.2
  boolean : v.1 = 1 → v.2 < 2

def uniqueAt (offset bits : Nat) : Node := ⟨"unique",offset,bits⟩

def probe (n : String) (as : List Node) := evalOp n (as.map fun a => (a.bits,0))

def scalarChunk (off : Nat) (n : String) (as : List Node) : List Op :=
  match probe n as with
  | .error e => trap e
  | .ok (w,_) => scalar n (uniqueAt off w) as

/-- A control transfer is distinct from every possible source fault. -/
def straight (l : Layout) : List Op → Frame → Except Fault (Option Frame)
  | [],f => .ok (some f)
  | i::is,f => match step l i f with
    | .error e => .error e
    | .ok (.advance 0 h) => straight l is h
    | _ => .ok none

structure ScalarOutput (f h : Frame) (off : Nat) (v : Value) : Prop where
  guest : h.guest = f.guest
  caller : h.caller = f.caller
  other : ∀ i, i ≠ off → h.unique.lookup i = f.unique.lookup i
  result : Operand h (uniqueAt off v.1) v

def ScalarSpec (f : Frame) (off : Nat) (signature result : Except Fault Value)
    (actual : Except Fault (Option Frame)) : Prop :=
  match result with
  | .error e => actual = .error e
  | .ok v => ∃ z h, signature = .ok (v.1,z) ∧ actual = .ok (some h) ∧ ScalarOutput f h off v
