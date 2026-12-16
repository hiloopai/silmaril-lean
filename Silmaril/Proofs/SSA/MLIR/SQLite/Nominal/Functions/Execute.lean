module

public import Silmaril.SSA.MLIR.SQLite.Nominal.Functions.SQLite

public section
namespace Silmaril.MLIR.SQLite.Nominal.Functions.Proofs

open Silmaril.SSA.SimpleProfiles (Tree Grants Heap readField writeField)
open Silmaril.SSA.SimpleProfiles.Nominal (Schema Objects runMemory lengthProgram length_shape)
open Arith (Env)

theorem length_tree (p : BitVec 64) (k : Nat) :
    run length.code (k+3) (.cons p .nil) =
      (lengthProgram.tree (p, ())).bind (fun v => .done (some (.cons v .nil))) := by
  rw [length_shape]
  let _ := treeMonad (SSA.SimpleProfiles.Nominal.length.opaque .mem)
  let input : Env [i64] := .cons p .nil
  let frame : CF.Frame (Label .i32) :=
    if (if p = 0#64 then 1#1 else 0#1).getLsbD 0 then ⟨.join, .cons 0#32 .nil⟩
    else ⟨.read, .nil⟩
  change CF.Ordered.runBlock length.code.block (CF.Ordered.Block.eval Body.eval)
    input (k+2) (length.code.block frame.label) (frame.args.append input) = _
  by_cases null : p = 0#64
  · have eq : frame = ⟨.join, .cons 0#32 .nil⟩ := by simp [frame, null]
    rw [eq, ite_eq_left null]
    rfl
  · have eq : frame = ⟨.read, .nil⟩ := by simp [frame, null]
    rw [eq, ite_eq_right null]
    rfl

theorem map_memory {s : Schema} {α β : Type} (t : Tree (s.opaque .mem) α)
    (f : α → β) (os : Objects) (g : Grants) (h : Heap) :
    runMemory os g (t.bind (fun a => .done (f a))) h =
      (runMemory os g t h).map (fun (v, h') => (f v, h')) := by
  induction t generalizing h with
  | done => rfl
  | ask op args next ih =>
    cases op with
    | read c =>
      obtain ⟨p, ⟨⟩⟩ := args
      simp only [Tree.bind, runMemory]
      split
      · cases (readField c.value.val.erase p c.off).runMem g h with
        | none => rfl
        | some pair => exact ih pair.1 pair.2
      · rfl
    | write c =>
      obtain ⟨p, v, ⟨⟩⟩ := args
      simp only [Tree.bind, runMemory]
      split
      · cases (writeField c.value.val.erase p c.off v).runMem g h with
        | none => rfl
        | some pair => exact ih () pair.2
      · rfl

end Silmaril.MLIR.SQLite.Nominal.Functions.Proofs
