module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoVP.Machine

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)
namespace PCode
namespace Proofs
variable (l : Layout) (f : Frame) (k : Code) (tail : Nat → List Op)
  (R : Value → Except Fault Flow) (H : Accepts l f k tail R)
include H

theorem narrow (a : Node) (x : Nat) (ha : f.read a = .ok x) :
    walk l (emit "SUBPIECE" (slot k 1) [a,constant 32 0] ::
      emit "INT_AND" (slot k 1) [slot k 1,constant 8 1] :: tail 1) f = R (1,x%2) := by
  rw [two _ _ _ _ _ "SUBPIECE" _ _ x 0 (x%256) (by decide) ha (read_const ..)
    (by simp [arithmetic,bitMod])]
  rw [two _ _ _ _ _ "INT_AND" _ _ (x%256) 1 (x%2) (by decide) (read_slot ..)
    (read_const ..) (by simp [arithmetic] <;> omega)]
  refine H _ _ _ rfl rfl ?_ ?_
  · intro u y h
    exact keep _ _ _ rfl u y (above _ _ _ _ _ (above _ _ _ _ _ h))
  · exact born _ _ _ _ (by omega)

theorem one1 (n : String) (a : Node) (x : Nat)
    (ha : Live f (k.length+1) a (1,x)) :
    walk l (aluCode k tail n [a]) f = (evalOp n [(1,x)] >>= R) := by
  generalize he : evalOp n [(1,x)] = res
  simp only [evalOp] at he
  split at he <;> subst_vars
  all_goals simp +decide [aluCode,evalOp,scalar,bind,Except.bind,ha.width]
  all_goals first
    | exact narrow _ _ _ _ _ H _ _ ha.value
    | refine Eq.trans (unary _ _ _ _ _ _ _ _ _ ha.value ?_) (finish _ _ _ _ H _ ?_)
    | refine Eq.trans (two _ _ _ _ _ "SUBPIECE" _ _ _ _ _ (by decide) ha.value (read_const ..) ?_)
        (finish _ _ _ _ H _ ?_)
  all_goals try have hm : x % 2 = x := Nat.mod_eq_of_lt (ha.boolean rfl)
  all_goals simp [arithmetic,ha.width,bitMod, *] <;> first | omega | split <;> omega

theorem one8 (n : String) (a : Node) (x : Nat)
    (ha : Live f (k.length+1) a (8,x)) :
    walk l (aluCode k tail n [a]) f = (evalOp n [(8,x)] >>= R) := by
  generalize he : evalOp n [(8,x)] = res
  simp only [evalOp] at he
  split at he <;> subst_vars
  all_goals simp +decide [aluCode,evalOp,scalar,bind,Except.bind,ha.width]
  all_goals first
    | exact narrow _ _ _ _ _ H _ _ ha.value
    | refine Eq.trans (unary _ _ _ _ _ _ _ _ _ ha.value ?_) (finish _ _ _ _ H _ ?_)
    | refine Eq.trans (two _ _ _ _ _ "SUBPIECE" _ _ _ _ _ (by decide) ha.value (read_const ..) ?_)
        (finish _ _ _ _ H _ ?_)
  all_goals first | omega | (rw [ha.width]; rfl)

theorem one32 (n : String) (a : Node) (x : Nat)
    (ha : Live f (k.length+1) a (32,x)) :
    walk l (aluCode k tail n [a]) f = (evalOp n [(32,x)] >>= R) := by
  generalize he : evalOp n [(32,x)] = res
  simp only [evalOp] at he
  split at he <;> subst_vars
  all_goals simp +decide [aluCode,evalOp,scalar,bind,Except.bind,ha.width]
  all_goals first
    | exact narrow _ _ _ _ _ H _ _ ha.value
    | refine Eq.trans (unary _ _ _ _ _ _ _ _ _ ha.value ?_) (finish _ _ _ _ H _ ?_)
    | refine Eq.trans (two _ _ _ _ _ "SUBPIECE" _ _ _ _ _ (by decide) ha.value (read_const ..) ?_)
        (finish _ _ _ _ H _ ?_)
  all_goals first | omega | (rw [ha.width]; rfl) | simp [arithmetic,bitMod]

theorem one64 (n : String) (a : Node) (x : Nat)
    (ha : Live f (k.length+1) a (64,x)) :
    walk l (aluCode k tail n [a]) f = (evalOp n [(64,x)] >>= R) := by
  generalize he : evalOp n [(64,x)] = res
  simp only [evalOp] at he
  split at he <;> subst_vars
  all_goals simp +decide [aluCode,evalOp,scalar,bind,Except.bind,ha.width]
  all_goals first
    | exact narrow _ _ _ _ _ H _ _ ha.value
    | refine Eq.trans (unary _ _ _ _ _ _ _ _ _ ha.value ?_) (finish _ _ _ _ H _ ?_)
    | refine Eq.trans (two _ _ _ _ _ "SUBPIECE" _ _ _ _ _ (by decide) ha.value (read_const ..) ?_)
        (finish _ _ _ _ H _ ?_)
  all_goals try have hm : x % 2 = x := Nat.mod_eq_of_lt (ha.boolean rfl)
  all_goals simp [arithmetic,bitMod, *] <;> first | omega | split <;> omega
