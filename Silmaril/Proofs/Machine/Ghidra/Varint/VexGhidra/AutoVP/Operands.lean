module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoVP.Scalar
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoVP.Unary

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)
namespace PCode
namespace Proofs

inductive Zip {α β : Type} (p : α → β → Prop) : List α → List β → Prop
  | nil : Zip p [] []
  | cons {a b as bs} : p a b → Zip p as bs → Zip p (a::as) (b::bs)

theorem Zip.mono {α β : Type} {p q : α → β → Prop} {as bs}
    (h : Zip p as bs) (H : ∀ a b, p a b → q a b) : Zip q as bs := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (H _ _ a) ih

theorem Zip.length {α β : Type} {p : α → β → Prop} {as bs}
    (h : Zip p as bs) : as.length = bs.length := by
  induction h <;> simp_all

variable (l : Layout) (f : Frame) (k : Code) (tail : Nat → List Op)
  (R : Value → Except Fault Flow) (H : Accepts l f k tail R)
include H

theorem alu (n : String) {as vs} (h : Zip (Live f (k.length+1)) as vs) :
    walk l (aluCode k tail n as) f = (evalOp n vs >>= R) := by
  cases h with
  | nil => simp [aluCode,evalOp,bind,Except.bind]
  | @cons a v as vs ha h =>
    obtain ⟨w,x⟩ := v
    cases h with
    | nil =>
      by_cases h1 : w = 1
      · subst w; exact one1 _ _ _ _ _ H _ _ _ ha
      by_cases h8 : w = 8
      · subst w; exact one8 _ _ _ _ _ H _ _ _ ha
      by_cases h32 : w = 32
      · subst w; exact one32 _ _ _ _ _ H _ _ _ ha
      by_cases h64 : w = 64
      · subst w; exact one64 _ _ _ _ _ H _ _ _ ha
      simp [aluCode,evalOp,bind,Except.bind,ha.width, *]
    | @cons b u bs us hb h =>
      obtain ⟨d,y⟩ := u
      cases h with
      | cons _ h => simp [aluCode,evalOp,bind,Except.bind,h.length]
      | nil =>
        by_cases hbin8 : w = 8 ∧ d = 8
        · obtain ⟨rfl,rfl⟩ := hbin8; exact bin8 _ _ _ _ _ H _ _ _ _ _ ha hb
        by_cases hbin32_32 : w = 32 ∧ d = 32
        · obtain ⟨rfl,rfl⟩ := hbin32_32; exact bin32_32 _ _ _ _ _ H _ _ _ _ _ ha hb
        by_cases hbin64_64 : w = 64 ∧ d = 64
        · obtain ⟨rfl,rfl⟩ := hbin64_64; exact bin64_64 _ _ _ _ _ H _ _ _ _ _ ha hb
        by_cases hbin32_8 : w = 32 ∧ d = 8
        · obtain ⟨rfl,rfl⟩ := hbin32_8; exact bin32_8 _ _ _ _ _ H _ _ _ _ _ ha hb
        by_cases hbin64_8 : w = 64 ∧ d = 8
        · obtain ⟨rfl,rfl⟩ := hbin64_8; exact bin64_8 _ _ _ _ _ H _ _ _ _ _ ha hb
        have invalid (a b : Nat) : evalOp n [(w,a),(d,b)] = .error (.unsupportedOp n 2) := by
          unfold evalOp
          split <;> grind
        simp [aluCode,ha.width,hb.width,invalid,bind,Except.bind]
