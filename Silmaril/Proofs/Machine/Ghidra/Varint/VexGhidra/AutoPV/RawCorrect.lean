module
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.IRSB

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV
open Codec
namespace IRSB

namespace Proofs

theorem size (v : Varnode) : (cell v).size = v.size := by cases v <;> rfl

theorem original (v : Varnode) : origin (cell v) = v := by
  cases v <;> simp [origin, cell]

theorem read (s : Scratch) (v : Varnode) : fetch s (cell v) = s.read v := by
  cases v <;> simp [fetch, cell, Scratch.read]
  split <;> simp_all

theorem update (s : Scratch) (x : Nat) (v : Varnode) :
    assign s x (cell v) = s.write v x := by
  cases v <;> simp [assign, cell, Scratch.write]

theorem operandInv (c : Cell) : parseOperand (operand c) = some c := by
  cases c <;> simp [parseOperand, operand]

theorem unaryInv (u : Unary) : parseUnary (nameUnary u) = some u := by
  cases u <;> decide

theorem binaryInv (p : Binary) : parseBinary (nameBinary p) = some p := by
  cases p <;> decide

theorem standardInv (p : Binary) (n : Nat) (name : String)
    (h : standard p n = some name) : parseStandard name = some p := by
  unfold standard at h
  split at h <;> cases h <;> decide

theorem widening_ok (u : Unary) (a d x : Nat) (name : String)
    (h : widening u a d = some name) :
    Vex.evalOp name [(8*a,x)] = .ok (8*d,u.eval d a x) := by
  unfold widening at h
  split at h <;> cases h <;> rfl

theorem extend_eq (u : Unary) (a d x : Nat) : extend u a d x = u.eval d a x := by
  cases h : widening u a d with
  | none => simp [extend, h]
  | some name => simp [extend, h, widening_ok _ _ _ x _ h]

theorem valueInv (n : Nat) (x : Value) : parseValue (encodeValue n x) = some x := by
  cases x with
  | load => simp [encodeValue, parseValue, operandInv]
  | unary u a =>
    by_cases h : u = .COPY
    · cases a <;> simp [h, encodeValue, parseValue, operand, parseOperand]
    · cases hw : widening u a.size n with
      | none => simp [h, hw, encodeValue, parseValue, unaryInv, operandInv]
      | some name =>
        have hu : u = .INT_SEXT := by unfold widening at hw; split at hw <;> simp_all
        simp only [encodeValue, ite_eq_right h, hw]
        cases a <;> simp [parseValue, operand, parseOperand, hu]
  | binary p a b =>
    cases h : standard p a.size with
    | none => simp [encodeValue, h, parseValue, binaryInv, operandInv]
    | some name =>
      simp only [encodeValue, h]
      split <;> simp [parseValue, standardInv _ _ _ h, operandInv]

theorem streamInv (k : Stream) (i : Nat) :
    parse i (types k) (statements i k) = some k := by
  induction k generalizing i <;> simp [types, statements, parse, guard, valueInv, operandInv, *]
  rename_i w k ih; cases w <;> rfl

theorem packetInv (p : Packet) : decode (assemble p) = some p := by
  rcases p with ⟨pc,len,_|k⟩ <;> simp [decode, assemble, guard, streamInv]

theorem written (l : Layout) (ft : Nat) (d : Cell) (k : Stream) (s : Scratch)
    (v : Nat) (m : State) :
    interpret l ft (write d k) s d.size v m =
      (assign s v d >>= fun s => interpret l ft k s d.size v m) := by
  cases d <;> rfl

theorem writtenNode (l : Layout) (ft : Nat) (d : Varnode) (k : Stream) (s : Scratch)
    (v : Nat) (m : State) :
    interpret l ft (write (cell d) k) s d.size v m =
      (s.write d v >>= fun s => interpret l ft k s d.size v m) := by
  simpa [size, update] using written l ft (cell d) k s v m

theorem checkRun (l : Layout) (ft : Nat) (ok : Bool) (k : Stream) (s : Scratch)
    (n v : Nat) (m : State) :
    interpret l ft (checked ok k) s n v m =
      (do unless ok do throw Fault.badWidth
          interpret l ft k s n v m) := by cases ok <;> rfl

theorem standard_ok (p : Binary) (n x y : Nat) (name : String)
    (h : standard p n = some name) :
    ∃ w, Vex.evalOp name [(8*n,x),(8*n,y)] = .ok (w,p.eval n x y) := by
  unfold standard at h
  split at h <;> cases h <;> first
  | exact ⟨_, rfl⟩
  | exact ⟨1, by simp [Vex.evalOp, Binary.eval]⟩

theorem arithmetic_eq (p : Binary) (n x y : Nat) : arithmetic p n x y = p.eval n x y := by
  cases h : standard p n with
  | none => simp [arithmetic, h]
  | some name =>
    obtain ⟨w, hw⟩ := standard_ok p n x y name h
    simp [arithmetic, h, hw]

theorem ops (l : Layout) (ft : Nat) (xs : List Op) (s : Scratch) (n v : Nat) (m : State) :
    interpret l ft (build xs) s n v m = executeOps l ft xs s m := by
  induction xs generalizing s n v m with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> first
    | solve | simp [build, checkRun, interpret, value, extend_eq, arithmetic_eq, read, size, writtenNode, ih,
        executeOps, bind_assoc]
    | cases xs <;> simp [build, checkRun, interpret, read, executeOps]
    all_goals
      rename_i t c
      cases h : s.read c <;> simp [Bind.bind, Except.bind, Functor.map, Except.map] <;>
        split <;> first | rfl | split <;> rfl

theorem instruction (i : Instr) (l : Layout) (r : Regs) (m : State) :
    step (translate i) l r m = i.step l r m := by
  unfold Instr.step
  split <;> simp_all [step, validate, guard, translate, packetInv, packet, linkage, ops]

theorem address (i : Instr) : (translate i).address = i.pc := by
  simp only [translate, assemble]
  split <;> rfl
theorem program (code : List Instr) (l : Layout) (n pc : Nat) (r : Regs) (m : State) :
    IRSB.execute (code.map translate) l n pc r m = Codec.execute code l n pc r m := by
  induction n generalizing pc r m with
  | zero => rfl
  | succ n ih =>
    rw [IRSB.execute, Codec.execute, List.find?_map]
    simp only [Function.comp_def, address]
    change (do
      let some b := (code.find? (fun (i : Instr) => i.pc == pc)).map translate | throw Fault.badPC
      match ← step b l r m with
      | .done a s => return (a, s)
      | .next t a s => IRSB.execute (code.map translate) l n t a s) = _
    cases code.find? (fun (i : Instr) => i.pc == pc) <;> simp [instruction, ih]
    congr 1

theorem checkedInv (ok : Bool) (k : Stream) :
    reconstruct (checked ok k) = reconstruct k := by
  cases ok <;> simp [checked, reconstruct]

theorem writeInv (d : Cell) (x : Value) (k : Stream) :
    reconstruct (.bind d.size x (write d k)) = restore d x :: reconstruct k := by
  cases d <;> rfl

theorem nodeInv (d : Varnode) (x : Value) (k : Stream) :
    reconstruct (.bind d.size x (write (cell d) k)) = restore (cell d) x :: reconstruct k := by
  simpa [size] using writeInv (cell d) x k

theorem inverse (xs : List Op) : reconstruct (build xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> first
    | solve | simp [build, checkedInv, nodeInv, restore, reconstruct, original, ih]
    | cases xs <;> simp_all [build, checkedInv, reconstruct, original]

theorem roundTrip (i : Instr) : reverse (translate i) = some i := by
  cases i with
  | mk pc len xs =>
    by_cases h : xs = linkage <;> simp [reverse, translate, packetInv, packet, h, inverse, guard]

theorem reverse_sound (b : B) (i : Instr) (h : reverse b = some i) : translate i = b := by
  unfold reverse at h
  cases hd : decode b <;> simp [hd, guard] at h
  split at h
  · cases h; assumption
  · contradiction

theorem reverseCode_sound (bs : List B) (xs : List Instr) (h : bs.mapM reverse = some xs) :
    xs.map translate = bs := by
  induction bs generalizing xs with
  | nil => simp_all
  | cons b bs ih =>
    cases hb : reverse b <;> cases hs : bs.mapM reverse <;>
      simp [List.mapM_cons, hb, hs] at h
    subst xs
    simp [reverse_sound _ _ hb, ih _ hs]
