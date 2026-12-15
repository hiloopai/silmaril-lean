module
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.Reverse

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV
open Codec
namespace Proofs

theorem ops (l : Layout) (ft : Nat) (xs : List Op) (s : Scratch) (e : List Nat) (m : State) :
    run l ft (lower xs) s e m = executeOps l ft xs s m := by
  induction xs generalizing s e m with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> first
    | solve | simp [lower, run, eval, executeOps, ih, bind_assoc,
        show ∀ (a : Nat) (k : Nat → Except Fault Flow), (Except.ok a >>= k) = k a from fun _ _ => rfl]
    | cases xs <;> simp [lower, run, eval, executeOps]
    all_goals
      rename_i t c
      cases h : s.read c <;> simp [Bind.bind, Except.bind, Functor.map, Except.map] <;>
        split <;> first | rfl | split <;> rfl

theorem instruction (i : Instr) (l : Layout) (r : Regs) (m : State) :
    step (compile i) l r m = i.step l r m := by
  unfold Instr.step
  split <;> simp_all [step, compile, linkage, run, ops]

theorem program (code : List Instr) (l : Layout) (n pc : Nat) (r : Regs) (m : State) :
    AutoPV.execute (code.map compile) l n pc r m = Codec.execute code l n pc r m := by
  induction n generalizing pc r m with
  | zero => rfl
  | succ n ih =>
    rw [AutoPV.execute, Codec.execute, List.find?_map]
    change (do
      let some b := (code.find? (fun (i : Instr) => i.pc == pc)).map compile | throw Fault.badPC
      match ← step b l r m with
      | .done a s => return (a, s)
      | .next t a s => AutoPV.execute (code.map compile) l n t a s) = _
    cases code.find? (fun (i : Instr) => i.pc == pc) <;> simp [instruction, ih]
    congr 1

theorem inverse (xs : List Op) : unpack (lower xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> first
    | solve | simp [lower, unpack, ih]
    | cases xs <;> simp_all [lower, unpack]

theorem roundTrip (i : Instr) : recover (compile i) = some i := by
  cases i with
  | mk pc size xs =>
    by_cases h : xs = linkage <;> simp [recover, compile, h, unpack, inverse]
