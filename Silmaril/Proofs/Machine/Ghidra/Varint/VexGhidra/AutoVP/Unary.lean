module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoVP.Straight

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)
namespace PCode
namespace Linear
variable (l : Layout) (f : Frame) (off : Nat)

theorem narrow (a : Node) (x : Nat) (ha : f.read a = .ok x) :
    ∃ h, straight l (emit "SUBPIECE" (uniqueAt off 1) [a,constant 32 0] ::
      emit "INT_AND" (uniqueAt off 1) [uniqueAt off 1,constant 8 1] :: []) f = .ok (some h) ∧ ScalarOutput f h off (1,x%2) := by
  rw [two _ _ _ _ _ "SUBPIECE" _ _ x 0 (x%256) (by decide) ha (read_const ..)
    (by simp [arithmetic,bitMod])]
  rw [two _ _ _ _ _ "INT_AND" _ _ (x%256) 1 (x%2) (by decide) (read_slot ..)
    (read_const ..) (by simp [arithmetic] <;> omega)]
  refine ⟨_,rfl,rfl,rfl,?_,⟨rfl,read_slot ..,by omega⟩⟩
  intro i ne
  rw [other _ _ _ _ ne,other _ _ _ _ ne]

theorem one1 (n : String) (a : Node) (x : Nat)
    (ha : Operand f a (1,x)) :
    ScalarSpec f off (probe n [a]) (evalOp n [(1,x)]) (straight l (scalarChunk off n [a]) f) := by
  generalize he : evalOp n [(1,x)] = res
  simp only [evalOp] at he
  split at he <;> subst_vars
  all_goals simp +decide [scalarChunk,probe,ScalarSpec,evalOp,scalar,ha.width]
  all_goals first
    | exact narrow _ _ _ _ _ ha.value
    | refine finish _ _ _ _ _ _ (unary _ _ _ _ _ _ _ _ _ ha.value ?_) ?_
    | refine finish _ _ _ _ _ _ (two _ _ _ _ _ "SUBPIECE" _ _ _ _ _ (by decide) ha.value (read_const ..) ?_) ?_
  all_goals try have hm : x % 2 = x := Nat.mod_eq_of_lt (ha.boolean rfl)
  all_goals simp [arithmetic,ha.width,bitMod, *] <;> first | omega | split <;> omega

theorem one8 (n : String) (a : Node) (x : Nat)
    (ha : Operand f a (8,x)) :
    ScalarSpec f off (probe n [a]) (evalOp n [(8,x)]) (straight l (scalarChunk off n [a]) f) := by
  generalize he : evalOp n [(8,x)] = res
  simp only [evalOp] at he
  split at he <;> subst_vars
  all_goals simp +decide [scalarChunk,probe,ScalarSpec,evalOp,scalar,ha.width]
  all_goals first
    | exact narrow _ _ _ _ _ ha.value
    | refine finish _ _ _ _ _ _ (unary _ _ _ _ _ _ _ _ _ ha.value ?_) ?_
    | refine finish _ _ _ _ _ _ (two _ _ _ _ _ "SUBPIECE" _ _ _ _ _ (by decide) ha.value (read_const ..) ?_) ?_
  all_goals first | omega | (rw [ha.width]; rfl)

theorem one32 (n : String) (a : Node) (x : Nat)
    (ha : Operand f a (32,x)) :
    ScalarSpec f off (probe n [a]) (evalOp n [(32,x)]) (straight l (scalarChunk off n [a]) f) := by
  generalize he : evalOp n [(32,x)] = res
  simp only [evalOp] at he
  split at he <;> subst_vars
  all_goals simp +decide [scalarChunk,probe,ScalarSpec,evalOp,scalar,ha.width]
  all_goals first
    | exact narrow _ _ _ _ _ ha.value
    | refine finish _ _ _ _ _ _ (unary _ _ _ _ _ _ _ _ _ ha.value ?_) ?_
    | refine finish _ _ _ _ _ _ (two _ _ _ _ _ "SUBPIECE" _ _ _ _ _ (by decide) ha.value (read_const ..) ?_) ?_
  all_goals first | omega | (rw [ha.width]; rfl) | simp [arithmetic,bitMod]

theorem complement64 (a : Node) (x mask : Nat) (ha : f.read a = .ok x) :
    ∃ h, straight l [emit "INT_AND" (uniqueAt off 64) [a,constant 64 mask],
      emit "INT_XOR" (uniqueAt off 64) [uniqueAt off 64,constant 64 mask]] f = .ok (some h) ∧
      ScalarOutput f h off (64,(x &&& mask) ^^^ mask) := by
  rw [two _ _ _ _ _ "INT_AND" _ _ x mask (x &&& mask) (by decide) ha (read_const ..) rfl,
      two _ _ _ _ _ "INT_XOR" _ _ (x &&& mask) mask ((x &&& mask) ^^^ mask)
        (by decide) (read_slot ..) (read_const ..) rfl]
  refine ⟨_,rfl,rfl,rfl,?_,⟨rfl,read_slot ..,by omega⟩⟩
  intro i ne
  rw [other _ _ _ _ ne,other _ _ _ _ ne]

theorem one64 (n : String) (a : Node) (x : Nat)
    (ha : Operand f a (64,x)) :
    ScalarSpec f off (probe n [a]) (evalOp n [(64,x)]) (straight l (scalarChunk off n [a]) f) := by
  generalize he : evalOp n [(64,x)] = res
  simp only [evalOp] at he
  split at he <;> subst_vars
  all_goals simp +decide [scalarChunk,probe,ScalarSpec,evalOp,scalar,ha.width]
  all_goals first
    | exact complement64 _ _ _ _ _ _ ha.value
    | exact narrow _ _ _ _ _ ha.value
    | refine finish _ _ _ _ _ _ (unary _ _ _ _ _ _ _ _ _ ha.value ?_) ?_
    | refine finish _ _ _ _ _ _ (two _ _ _ _ _ "SUBPIECE" _ _ _ _ _ (by decide) ha.value (read_const ..) ?_) ?_
  all_goals try have hm : x % 2 = x := Nat.mod_eq_of_lt (ha.boolean rfl)
  all_goals simp [arithmetic,bitMod, *] <;> first | omega | split <;> omega
