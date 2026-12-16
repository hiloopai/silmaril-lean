module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP.Straight

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)
namespace PCode
namespace Linear

def put (f : Frame) (off v : Nat) : Frame := {f with unique := (off,v)::f.unique}

variable (l : Layout) (f : Frame) (off w : Nat) (is : List Op)

@[simp] theorem write_slot (v : Nat) :
    f.write (uniqueAt off w) v = .ok (put f off v) := rfl

@[simp] theorem read_slot (v : Nat) :
    (put f off v).read (uniqueAt off w) = .ok v := by simp [put,Frame.read,uniqueAt]

@[simp] theorem read_const (v : Nat) : f.read (constant w v) = .ok v := rfl

@[simp] theorem trapped (e : Fault) : straight l (trap e) f = .error e := rfl

theorem other (v i : Nat) (h : i ≠ off) :
    (put f off v).unique.lookup i = f.unique.lookup i := by
  have no : (i == off) = false := by simp [h]
  simp [put,List.lookup,no]

theorem output (v : Nat) (b : w = 1 → v < 2) :
    ScalarOutput f (put f off v) off (w,v) :=
  ⟨rfl,rfl,other f off v,⟨rfl,read_slot f off w v,b⟩⟩
@[simp] theorem slot_bits : (uniqueAt off w).bits = w := rfl

theorem unary (op : String) (a : Node) (v z : Nat)
    (ha : f.read a = .ok v) (hz : arithmetic op a.bits w v 0 = .ok z) :
    straight l (emit op (uniqueAt off w) [a] :: is) f = straight l is (put f off z) := by
  rw [straight]
  simp [step, emit, ha, hz, bind, Except.bind, pure, Except.pure]

theorem two (op : String) (a b : Node) (v u z : Nat)
    (hn : op ≠ "LOAD") (ha : f.read a = .ok v) (hb : f.read b = .ok u)
    (hz : arithmetic op a.bits w v u = .ok z) :
    straight l (emit op (uniqueAt off w) [a,b] :: is) f = straight l is (put f off z) := by
  rw [straight]
  simp [step, emit, hn, ha, hb, hz, bind, Except.bind, pure, Except.pure]

theorem guardShift (b : Node) (v : Nat) (hb : f.read b = .ok v) :
    straight l (effect "CALLOTHER" [constant 32 1,constant 8 w,b] :: is) f =
    if v < w then straight l is f else .error (.shiftOutOfRange w v) := by
  rw [straight]
  by_cases h : v < w <;> simp [step,effect,constant,h,hb,bind,Except.bind,pure,Except.pure,throw,throwThe]
  rfl

theorem finish (v : Nat) (eq : straight l is f = straight l [] (put f off v))
    (b : w = 1 → v < 2) :
    ∃ h, straight l is f = .ok (some h) ∧ ScalarOutput f h off (w,v) :=
  ⟨_,eq,output f off w v b⟩
end Linear
theorem Zip.mono {α β : Type} {p q : α → β → Prop} {as bs}
    (h : Zip p as bs) (H : ∀ a b, p a b → q a b) : Zip q as bs := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (H _ _ a) ih

theorem Zip.length {α β : Type} {p : α → β → Prop} {as bs}
    (h : Zip p as bs) : as.length = bs.length := by
  induction h <;> simp_all
