module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoVP.Operands

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)
namespace PCode
namespace Proofs

theorem widths {f n as vs} (h : Zip (Live f n) as vs) :
    as.map Node.bits = vs.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [a.width,ih]

theorem helper (l : Layout) (f : Frame) (k : Code) (tail : Nat → List Op)
    (R : Value → Except Fault Flow) (H : Accepts l f k tail R)
    (n : String) (w : Nat) {as vs} (h : Zip (Live f (k.length+1)) as vs) :
    walk l (if n == "amd64g_calculate_condition" && w == 64 &&
        as.map Node.bits == [64,64,64,64,64] then
      emit "CALLOTHER" (slot k w) (constant 32 2 :: as) :: tail w
    else trap (.unsupportedCCall n w as.length)) f = (evalCCall n w vs >>= R) := by
  rw [widths h,h.length]
  unfold evalCCall
  generalize he : (vs.map Prod.fst) = ws
  split
  · simp_all only [Bool.and_eq_true, beq_iff_eq]
    rename_i ok
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := ok
    obtain ⟨a,b,c,d,e,rfl⟩ : ∃ a b c d e, vs = [(64,a),(64,b),(64,c),(64,d),(64,e)] := by
      simp [List.map_eq_cons_iff] at he
      grind
    cases h with | cons ha h =>
      cases h with | cons hb h =>
        cases h with | cons hc h =>
          cases h with | cons hd h =>
            cases h with | cons _ h =>
              cases h
              rw [walk_cons]
              simp [step,emit,constant,ha.value,hb.value,hc.value,hd.value,bind,Except.bind,pure,Except.pure]
              cases evalFlags b c d with
              | error => rfl
              | ok flags =>
                simp only
                cases evalCondCode a flags with
                | error => rfl
                | ok => exact finish _ _ _ 64 H _ (by omega)
  · rw [trapped]
    split <;> simp_all [bind,Except.bind]
