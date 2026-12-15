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

theorem bin8 (n : String) (a b : Node) (x y : Nat)
    (ha : Live f (k.length+1) a (8,x)) (hb : Live f (k.length+1) b (8,y)) :
    walk l (aluCode k tail n [a,b]) f = (evalOp n [(8,x),(8,y)] >>= R) := by
  generalize he : evalOp n [(8,x),(8,y)] = res
  simp only [evalOp] at he
  split at he <;> subst_vars
  all_goals simp +decide [aluCode,evalOp,scalar,binary,bind,Except.bind,ha.width,hb.width]
  all_goals try rw [guardShift _ _ _ _ _ _ hb.value]
  all_goals try split <;> simp_all only
  all_goals first | rfl | (
    refine Eq.trans (two _ _ _ _ _ _ _ _ _ _ _ (by decide) ha.value hb.value ?_)
      (finish _ _ _ _ H _ ?_)
    · rw [ha.width]; simp [arithmetic,bitMod]
    · first | omega | split <;> omega)

theorem bin32_32 (n : String) (a b : Node) (x y : Nat)
    (ha : Live f (k.length+1) a (32,x)) (hb : Live f (k.length+1) b (32,y)) :
    walk l (aluCode k tail n [a,b]) f = (evalOp n [(32,x),(32,y)] >>= R) := by
  generalize he : evalOp n [(32,x),(32,y)] = res
  simp only [evalOp] at he
  split at he <;> subst_vars
  all_goals simp +decide [aluCode,evalOp,scalar,binary,bind,Except.bind,ha.width,hb.width]
  all_goals try rw [guardShift _ _ _ _ _ _ hb.value]
  all_goals try split <;> simp_all only
  all_goals first | rfl | (
    refine Eq.trans (two _ _ _ _ _ _ _ _ _ _ _ (by decide) ha.value hb.value ?_)
      (finish _ _ _ _ H _ ?_)
    · rw [ha.width]; simp [arithmetic,bitMod]
    · first | omega | split <;> omega)

theorem bin64_64 (n : String) (a b : Node) (x y : Nat)
    (ha : Live f (k.length+1) a (64,x)) (hb : Live f (k.length+1) b (64,y)) :
    walk l (aluCode k tail n [a,b]) f = (evalOp n [(64,x),(64,y)] >>= R) := by
  generalize he : evalOp n [(64,x),(64,y)] = res
  simp only [evalOp] at he
  split at he <;> subst_vars
  all_goals simp +decide [aluCode,evalOp,scalar,binary,bind,Except.bind,ha.width,hb.width]
  all_goals try rw [guardShift _ _ _ _ _ _ hb.value]
  all_goals try split <;> simp_all only
  all_goals first | rfl | (
    refine Eq.trans (two _ _ _ _ _ _ _ _ _ _ _ (by decide) ha.value hb.value ?_)
      (finish _ _ _ _ H _ ?_)
    · rw [ha.width]; simp [arithmetic,bitMod]
    · first | omega | split <;> omega)

theorem bin32_8 (n : String) (a b : Node) (x y : Nat)
    (ha : Live f (k.length+1) a (32,x)) (hb : Live f (k.length+1) b (8,y)) :
    walk l (aluCode k tail n [a,b]) f = (evalOp n [(32,x),(8,y)] >>= R) := by
  generalize he : evalOp n [(32,x),(8,y)] = res
  simp only [evalOp] at he
  split at he <;> subst_vars
  all_goals simp +decide [aluCode,evalOp,scalar,binary,bind,Except.bind,ha.width,hb.width]
  all_goals try rw [guardShift _ _ _ _ _ _ hb.value]
  all_goals try split <;> simp_all only
  all_goals first | rfl | (
    refine Eq.trans (two _ _ _ _ _ _ _ _ _ _ _ (by decide) ha.value hb.value ?_)
      (finish _ _ _ _ H _ ?_)
    · rw [ha.width]; simp [arithmetic,bitMod]
    · first | omega | split <;> omega)

theorem bin64_8 (n : String) (a b : Node) (x y : Nat)
    (ha : Live f (k.length+1) a (64,x)) (hb : Live f (k.length+1) b (8,y)) :
    walk l (aluCode k tail n [a,b]) f = (evalOp n [(64,x),(8,y)] >>= R) := by
  generalize he : evalOp n [(64,x),(8,y)] = res
  simp only [evalOp] at he
  split at he <;> subst_vars
  all_goals simp +decide [aluCode,evalOp,scalar,binary,bind,Except.bind,ha.width,hb.width]
  all_goals try rw [guardShift _ _ _ _ _ _ hb.value]
  all_goals try split <;> simp_all only
  all_goals first | rfl | (
    refine Eq.trans (two _ _ _ _ _ _ _ _ _ _ _ (by decide) ha.value hb.value ?_)
      (finish _ _ _ _ H _ ?_)
    · rw [ha.width]; simp [arithmetic,bitMod]
    · first | omega | split <;> omega)
