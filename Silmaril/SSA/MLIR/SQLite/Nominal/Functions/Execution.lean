module

public import Silmaril.SSA.MLIR.SQLite.Nominal.Functions.SQLite
import Silmaril.Proofs.SSA.MLIR.SQLite.Nominal.Functions.Execute

/-! The checked MLIR functions emit exactly the metadata-bearing requests
of the corresponding intrinsic SSA terms. -/

public section
namespace Silmaril.MLIR.SQLite.Nominal.Functions

open Silmaril.SSA.SimpleProfiles (Tree Grants Heap)
open Silmaril.SSA.SimpleProfiles.Nominal (Schema Objects runMemory runHelpers versionProgram
  lengthProgram fileProgram enterProgram lengthObjects lengthSpec endpoint sizeOut mutex)
open Silmaril.SSA.SQLite.CallsABI.Nominal (PtrContext DataPtr reconstruct?)
open Arith (Env)

theorem version_tree (k : Nat) :
    run version.code (k+1) .nil =
      (versionProgram.tree ()).bind (fun v => .done (some (.cons v .nil))) := rfl

theorem length_tree (p : BitVec 64) (k : Nat) :
    run length.code (k+3) (.cons p .nil) =
      (lengthProgram.tree (p, ())).bind (fun v => .done (some (.cons v .nil))) :=
  Proofs.length_tree p k

theorem size_tree (p out : BitVec 64) (k : Nat) :
    run size.code (k+1) (.cons p (.cons out .nil)) =
      (fileProgram.tree (p, out, ())).bind (fun v => .done (some (.cons v .nil))) := rfl

theorem enter_tree (p : BitVec 64) (k : Nat) :
    run enter.code (k+1) (.cons p .nil) =
      (enterProgram.tree (p, ())).bind (fun _ => .done (some .nil)) := rfl

/-- Change the return representation without changing any rejection or heap update. -/
theorem map_memory {s : Schema} {α β : Type} (t : Tree (s.opaque .mem) α)
    (f : α → β) (os : Objects) (g : Grants) (h : Heap) :
    runMemory os g (t.bind (fun a => .done (f a))) h =
      (runMemory os g t h).map (fun (v, h') => (f v, h')) :=
  Proofs.map_memory t f os g h

/-- Check the original descriptor even for null, before executing the
projected getter. Use only the recovered packet and the shared object table. -/
@[expose] def lengthVoid (ctx : PtrContext Nat) (p : DataPtr Nat "void") (g : Grants) (h : Heap) :
    Option (Option (Env [i32]) × Heap) := do
  let q ← reconstruct? SSA.SimpleProfiles.Nominal.length.locals ctx lengthSpec p
  runMemory (lengthObjects ctx p) g (run length.voidPtr.code 3 (.cons q.val.bits .nil)) h

theorem length_packet (ctx : PtrContext Nat) (p : DataPtr Nat "void") (g : Grants) (h : Heap) :
    lengthVoid ctx p g h = (SSA.SimpleProfiles.Nominal.lengthPacket ctx p g h).map
      (fun (v, after) => (some (.cons v .nil), after)) := by
  unfold lengthVoid SSA.SimpleProfiles.Nominal.lengthPacket
  cases reconstruct? _ ctx lengthSpec p <;> simp only [bind, Option.bind]
  · rfl
  · erw [Function.run_project, length_tree _ 0, map_memory]; rfl

private theorem returned (t : Tree SSA.SimpleProfiles.memory (BitVec 32)) (g : Grants) (h : Heap) :
    (t.runMem g h).map (fun (v, after) => (some (Env.cons (w := i32) v .nil), after)) =
      (t.bind (fun v => .done (some (Env.cons (w := i32) v .nil)))).runMem g h := by
  rw [SSA.SimpleProfiles.runMem_bind]
  cases t.runMem g h <;> rfl

/-- Under checked reconstruction, the earlier byte-level MLIR getter
has exactly the same observation, including access denial. -/
theorem length_compatible (ctx : PtrContext Nat) (p : DataPtr Nat lengthSpec.tag)
    (valid : p.valid SSA.SimpleProfiles.Nominal.length.locals ctx lengthSpec) (g : Grants) (h : Heap) :
    lengthVoid ctx p.voidPtr g h = (run strLength 3 (.cons p.bits .nil)).runMem g h := by
  erw [length_packet, SSA.SimpleProfiles.Nominal.lengthPacket_eq _ _ valid,
    strLength_ssa _ 0, SSA.SimpleProfiles.length_tree]
  exact returned _ g h

/-- The raw copy uses the same snapshot and grants once both nominal
object checks succeed. The two data windows may alias. -/
theorem size_compatible (os : Objects) (g : Grants) (h : Heap) (p out : BitVec 64)
    (rd : endpoint.live os p) (wr : sizeOut.live os out) :
    runMemory os g (run size.voidPtr.code 1 (.cons p (.cons out .nil))) h =
      (run fileSize 1 (.cons p (.cons out .nil))).runMem g h := by
  erw [Function.run_project, size_tree _ _ 0, map_memory, SSA.SimpleProfiles.Nominal.file_checked _ _ _ _ _ rd wr,
    fileSize_ssa _ _ 0, SSA.SimpleProfiles.fileSize_tree]
  exact returned _ g h

/-- Erasure retains the check for equal allocation identities at the
embedded member, followed by the entire external call relation. -/
theorem enter_compatible {W E} (os : W → Objects) (m : SSA.SQLite.CallsABI.Model W E)
    (p : BitVec 64) (w : W) (tr : List E) (w' : W) :
    runHelpers os m (run enter.voidPtr.code 1 (.cons p .nil)) w tr (some .nil) w' ↔
      mutex.live (os w) p ∧ (run mutexEnter 1 (.cons p .nil)).runCalls m w tr (some .nil) w' := Iff.rfl

end Silmaril.MLIR.SQLite.Nominal.Functions
