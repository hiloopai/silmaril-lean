module
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.IRSB
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.Thms

import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoPV.RawCorrect

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV
open Codec
namespace IRSB


theorem streamInv (k : Stream) (i : Nat) :
    parse i (types k) (statements i k) = some k :=
  Proofs.streamInv k i

theorem packetInv (p : Packet) : decode (assemble p) = some p :=
  Proofs.packetInv p

theorem standard_ok (p : Binary) (n x y : Nat) (name : String)
    (h : standard p n = some name) :
    ∃ w, Vex.evalOp name [(8*n,x),(8*n,y)] = .ok (w,p.eval n x y) :=
  Proofs.standard_ok p n x y name h

theorem ops (l : Layout) (ft : Nat) (xs : List Op) (s : Scratch) (n v : Nat) (m : State) :
    interpret l ft (build xs) s n v m = executeOps l ft xs s m :=
  Proofs.ops l ft xs s n v m

theorem instruction (i : Instr) (l : Layout) (r : Regs) (m : State) :
    step (translate i) l r m = i.step l r m :=
  Proofs.instruction i l r m

theorem program (code : List Instr) (l : Layout) (n pc : Nat) (r : Regs) (m : State) :
    IRSB.execute (code.map translate) l n pc r m = Codec.execute code l n pc r m :=
  Proofs.program code l n pc r m

theorem roundTrip (i : Instr) : reverse (translate i) = some i :=
  Proofs.roundTrip i

theorem reverse_sound (b : B) (i : Instr) (h : reverse b = some i) : translate i = b :=
  Proofs.reverse_sound b i h

theorem reverseCode_sound (bs : List B) (xs : List Instr) (h : bs.mapM reverse = some xs) :
    xs.map translate = bs :=
  Proofs.reverseCode_sound bs xs h

theorem reverseCode (xs : List Instr) :
    (xs.map translate).mapM reverse = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, roundTrip, ih]

theorem reverseProgram (bs : List B) (xs : List Instr) (h : bs.mapM reverse = some xs)
    (l : Layout) (n pc : Nat) (r : Regs) (m : State) :
    Codec.execute xs l n pc r m = IRSB.execute bs l n pc r m := by
  rw [← reverseCode_sound bs xs h, program]

theorem from_compiled (i : Instr) : fromIntermediate (compile i) = some (translate i) := by
  simp [fromIntermediate, AutoPV.roundTrip]

theorem to_compiled (i : Instr) : toIntermediate (translate i) = some (compile i) := by
  simp [toIntermediate, roundTrip]

theorem intermediateProgram (xs : List Instr) (l : Layout) (n pc : Nat) (r : Regs) (m : State) :
    IRSB.execute (xs.map translate) l n pc r m = AutoPV.execute (xs.map compile) l n pc r m := by
  rw [program, AutoPV.program]

theorem widening_ok (u : Unary) (a d x : Nat) (name : String)
    (h : widening u a d = some name) :
    Vex.evalOp name [(8*a,x)] = .ok (8*d,u.eval d a x) :=
  Proofs.widening_ok u a d x name h
