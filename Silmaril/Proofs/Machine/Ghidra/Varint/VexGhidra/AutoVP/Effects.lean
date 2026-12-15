module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoVP.Env

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)
namespace PCode
namespace Proofs

variable (l : Layout) (f : Frame) (k : Code) (is : List Op)

theorem conditional (a c : Node) (w v : Nat) (h : Live f (k.length+1) c (w,v)) :
    step l (effect "CBRANCH" [a,c]) f =
      .ok (if (if w == 1 then v == 1 else v != 0) then jump f a else .advance 0 f) := by
  simp only [step,effect,h.value,bind,Except.bind,pure,Except.pure]
  have b := h.boolean
  by_cases e : w = 1 <;> simp [e] at * <;> grind

theorem readCheck (g : Guest) (o w : Nat) :
    match Guest.read {} o w,g.read o w with
    | .error a,.error b => a = b
    | .ok _,.ok _ => w ≠ 1
    | _,_ => False := by
  grind [Guest.read]

theorem writeCheck (g : Guest) (o w v : Nat) :
    match Guest.write {} o w 0,g.write o w v with
    | .error a,.error b => a = b
    | .ok _,.ok _ => True
    | _,_ => False := by
  grind [Guest.write]
