module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoVP.Straight

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)
namespace PCode
namespace Linear
variable (l : Layout) (f : Frame) (off : Nat)

theorem bin8 (n : String) (a b : Node) (x y : Nat)
    (ha : Operand f a (8,x)) (hb : Operand f b (8,y)) :
    ScalarSpec f off (probe n [a,b]) (evalOp n [(8,x),(8,y)]) (straight l (scalarChunk off n [a,b]) f) := by
  generalize he : evalOp n [(8,x),(8,y)] = res
  simp only [evalOp] at he
  split at he <;> subst_vars
  all_goals simp +decide [scalarChunk,probe,ScalarSpec,evalOp,scalar,binary,ha.width,hb.width]
  all_goals try (rw [guardShift _ _ _ _ _ _ hb.value]; by_cases cond : y < a.bits <;> simp only [ha.width] at cond <;> simp [cond])
  all_goals first | rfl | (
    refine finish _ _ _ _ _ _ (two _ _ _ _ _ _ _ _ _ _ _ (by decide) ha.value hb.value ?_) ?_
    · rw [ha.width]; simp [arithmetic,bitMod]
    · first | omega | split <;> omega)

theorem bin32_32 (n : String) (a b : Node) (x y : Nat)
    (ha : Operand f a (32,x)) (hb : Operand f b (32,y)) :
    ScalarSpec f off (probe n [a,b]) (evalOp n [(32,x),(32,y)]) (straight l (scalarChunk off n [a,b]) f) := by
  generalize he : evalOp n [(32,x),(32,y)] = res
  simp only [evalOp] at he
  split at he <;> subst_vars
  all_goals simp +decide [scalarChunk,probe,ScalarSpec,evalOp,scalar,binary,ha.width,hb.width]
  all_goals try (rw [guardShift _ _ _ _ _ _ hb.value]; by_cases cond : y < a.bits <;> simp only [ha.width] at cond <;> simp [cond])
  all_goals first | rfl | (
    refine finish _ _ _ _ _ _ (two _ _ _ _ _ _ _ _ _ _ _ (by decide) ha.value hb.value ?_) ?_
    · rw [ha.width]; simp [arithmetic,bitMod]
    · first | omega | split <;> omega)

theorem bin64_64 (n : String) (a b : Node) (x y : Nat)
    (ha : Operand f a (64,x)) (hb : Operand f b (64,y)) :
    ScalarSpec f off (probe n [a,b]) (evalOp n [(64,x),(64,y)]) (straight l (scalarChunk off n [a,b]) f) := by
  generalize he : evalOp n [(64,x),(64,y)] = res
  simp only [evalOp] at he
  split at he <;> subst_vars
  all_goals simp +decide [scalarChunk,probe,ScalarSpec,evalOp,scalar,binary,ha.width,hb.width]
  all_goals try (rw [guardShift _ _ _ _ _ _ hb.value]; by_cases cond : y < a.bits <;> simp only [ha.width] at cond <;> simp [cond])
  all_goals first | rfl | (
    refine finish _ _ _ _ _ _ (two _ _ _ _ _ _ _ _ _ _ _ (by decide) ha.value hb.value ?_) ?_
    · rw [ha.width]; simp [arithmetic,bitMod]
    · first | omega | split <;> omega)

theorem bin32_8 (n : String) (a b : Node) (x y : Nat)
    (ha : Operand f a (32,x)) (hb : Operand f b (8,y)) :
    ScalarSpec f off (probe n [a,b]) (evalOp n [(32,x),(8,y)]) (straight l (scalarChunk off n [a,b]) f) := by
  generalize he : evalOp n [(32,x),(8,y)] = res
  simp only [evalOp] at he
  split at he <;> subst_vars
  all_goals simp +decide [scalarChunk,probe,ScalarSpec,evalOp,scalar,binary,ha.width,hb.width]
  all_goals try (rw [guardShift _ _ _ _ _ _ hb.value]; by_cases cond : y < a.bits <;> simp only [ha.width] at cond <;> simp [cond])
  all_goals first | rfl | (
    refine finish _ _ _ _ _ _ (two _ _ _ _ _ _ _ _ _ _ _ (by decide) ha.value hb.value ?_) ?_
    · rw [ha.width]; simp [arithmetic,bitMod]
    · first | omega | split <;> omega)

theorem bin64_8 (n : String) (a b : Node) (x y : Nat)
    (ha : Operand f a (64,x)) (hb : Operand f b (8,y)) :
    ScalarSpec f off (probe n [a,b]) (evalOp n [(64,x),(8,y)]) (straight l (scalarChunk off n [a,b]) f) := by
  generalize he : evalOp n [(64,x),(8,y)] = res
  simp only [evalOp] at he
  split at he <;> subst_vars
  all_goals simp +decide [scalarChunk,probe,ScalarSpec,evalOp,scalar,binary,ha.width,hb.width]
  all_goals try (rw [guardShift _ _ _ _ _ _ hb.value]; by_cases cond : y < a.bits <;> simp only [ha.width] at cond <;> simp [cond])
  all_goals first | rfl | (
    refine finish _ _ _ _ _ _ (two _ _ _ _ _ _ _ _ _ _ _ (by decide) ha.value hb.value ?_) ?_
    · rw [ha.width]; simp [arithmetic,bitMod]
    · first | omega | split <;> omega)
