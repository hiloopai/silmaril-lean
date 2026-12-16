module
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.Reverse

import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoPV.Correct

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV
open Codec

theorem ops (l : Layout) (ft : Nat) (xs : List Op) (s : Scratch) (e : List Nat) (m : State) :
    run l ft (lower xs) s e m = executeOps l ft xs s m :=
  Proofs.ops l ft xs s e m

theorem instruction (i : Instr) (l : Layout) (r : Regs) (m : State) :
    step (compile i) l r m = i.step l r m :=
  Proofs.instruction i l r m

theorem program (code : List Instr) (l : Layout) (n pc : Nat) (r : Regs) (m : State) :
    AutoPV.execute (code.map compile) l n pc r m = Codec.execute code l n pc r m :=
  Proofs.program code l n pc r m

theorem inverse (xs : List Op) : unpack (lower xs) = xs :=
  Proofs.inverse xs

theorem roundTrip (i : Instr) : recover (compile i) = some i :=
  Proofs.roundTrip i

theorem recover_sound (b : Block) (i : Instr) (h : recover b = some i) :
    compile i = b := by
  simp only [recover] at h
  split at h <;> simp_all

theorem recoverCode (code : List Instr) :
    (code.map compile).mapM recover = some code := by
  induction code with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, roundTrip, ih]

theorem recovered_step (b : Block) (i : Instr) (h : recover b = some i)
    (l : Layout) (r : Regs) (m : State) : step b l r m = i.step l r m := by
  rw [← recover_sound b i h, instruction]
