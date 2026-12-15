module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoVP.Scalar
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoVP.Unary

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)
namespace PCode
namespace Linear

variable (l : Layout) (f : Frame) (off : Nat)

theorem alu (n : String) {as vs} (h : Zip (Operand f) as vs) :
    ScalarSpec f off (probe n as) (evalOp n vs) (straight l (scalarChunk off n as) f) := by
  cases h with
  | nil => simp [scalarChunk,probe,ScalarSpec,evalOp]
  | @cons a v as vs ha h =>
    obtain ⟨w,x⟩ := v
    cases h with
    | nil =>
      by_cases h1 : w = 1
      · subst w; exact one1 _ _ _ _ _ _ ha
      by_cases h8 : w = 8
      · subst w; exact one8 _ _ _ _ _ _ ha
      by_cases h32 : w = 32
      · subst w; exact one32 _ _ _ _ _ _ ha
      by_cases h64 : w = 64
      · subst w; exact one64 _ _ _ _ _ _ ha
      simp [scalarChunk,probe,ScalarSpec,evalOp,ha.width, *]
    | @cons b u bs us hb h =>
      obtain ⟨d,y⟩ := u
      cases h with
      | cons _ h => simp [scalarChunk,probe,ScalarSpec,evalOp,h.length]
      | nil =>
        by_cases hbin8 : w = 8 ∧ d = 8
        · obtain ⟨rfl,rfl⟩ := hbin8; exact bin8 _ _ _ _ _ _ _ _ ha hb
        by_cases hbin32_32 : w = 32 ∧ d = 32
        · obtain ⟨rfl,rfl⟩ := hbin32_32; exact bin32_32 _ _ _ _ _ _ _ _ ha hb
        by_cases hbin64_64 : w = 64 ∧ d = 64
        · obtain ⟨rfl,rfl⟩ := hbin64_64; exact bin64_64 _ _ _ _ _ _ _ _ ha hb
        by_cases hbin32_8 : w = 32 ∧ d = 8
        · obtain ⟨rfl,rfl⟩ := hbin32_8; exact bin32_8 _ _ _ _ _ _ _ _ ha hb
        by_cases hbin64_8 : w = 64 ∧ d = 8
        · obtain ⟨rfl,rfl⟩ := hbin64_8; exact bin64_8 _ _ _ _ _ _ _ _ ha hb
        have invalid (a b : Nat) : evalOp n [(w,a),(d,b)] = .error (.unsupportedOp n 2) := by
          unfold evalOp
          split <;> grind
        simp [scalarChunk,probe,ScalarSpec,ha.width,hb.width,invalid]
