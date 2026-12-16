module

import Silmaril.Machine.MemInterface.V2.Sail.Bulk.Institution
import Silmaril.Machine.MemInterface.V2.Sail.Bulk.SC.Thms
import Silmaril.Machine.MemInterface.V2.Sail.Bulk.SSA.Iter
import Lean

/-! # Executable regressions and kernel-checked counterexamples -/

namespace Silmaril.Machine.MemInterface.V2.Sail.Bulk.Tests

open Silmaril.X86.MemoryModel.Tso

def masks : List Mask := do
  let s ← [false, true]
  let c ← [false, true]
  let m ← [false, true]
  return ⟨s, c, m⟩

example : masks.Nodup ∧ masks.length = 8 := by decide
example (a : Mask) : a ∈ masks := by
  rcases a with ⟨s,c,m⟩
  cases s <;> cases c <;> cases m <;> decide

def heap : Mem := fun x => if x < 6 then some (BitVec.ofNat 8 x) else none

-- Only offsets 1 through 5 are ordinary. Offset 6 is unmapped and 0
-- is excluded by the object policy, even for a zero-length call.
def region := SC.privateRegion 1 7 (fun _ => true)
def port := SC.port fun (_ : Nat) _ => region

def observe (c : Call) : Option (Outcome × List Nat) :=
  (port.loop 0 c heap).map fun (r, h) =>
    (r, (List.range 6).map fun i => ((h i).getD 0).toNat)

example : observe ⟨2, .memmove 1, 4⟩ = some (.ok 2, [0,1,1,2,3,4]) := by decide
example : observe ⟨1, .memmove 2, 4⟩ = some (.ok 1, [0,2,3,4,5,5]) := by decide
example : observe ⟨1, .memmove 1, 5⟩ = some (.ok 1, [0,1,2,3,4,5]) := by decide
example : observe ⟨3, .memcpy 1, 2⟩ = some (.ok 3, [0,1,2,1,2,5]) := by decide
example : observe ⟨2, .memcpy 1, 4⟩ = some (.ub .overlap, [0,1,2,3,4,5]) := by decide
example : observe ⟨1, .memcpy 1, 1⟩ = some (.ub .overlap, [0,1,2,3,4,5]) := by decide
example : observe ⟨7, .memcpy 7, 0⟩ = some (.ok 7, [0,1,2,3,4,5]) := by decide
example : observe ⟨0, .memset 0, 0⟩ = some (.ub .destination, [0,1,2,3,4,5]) := by decide
example : observe ⟨1, .memcpy 5, 2⟩ = some (.ub .source, [0,1,2,3,4,5]) := by decide
example : observe ⟨5, .memset 3, 2⟩ = some (.ub .destination, [0,1,2,3,4,5]) := by decide
example : observe ⟨2, .memset (-1), 2⟩ = some (.ok 2, [0,1,255,255,4,5]) := by decide
example : observe ⟨4, .memset 258, 2⟩ = some (.ok 4, [0,1,2,3,2,2]) := by decide

-- A forward-only move destroys a still-needed input on a right shift.
example : walk false (.bytes 1) 2 0 4 heap 3 ≠ paint (.bytes 1) 2 0 4 heap 3 := by decide

-- A concurrent observer of the loop can see neither endpoint.
example : let h := walk false (.constant 9) 1 0 1 (fun _ => 0)
    (h 1, h 2) ≠ (0,0) ∧ (h 1, h 2) ≠ (9,9) := by decide

def shadow : Heap (Cell Nat) := fun _ => ⟨17, false, some 9⟩
example : walk true ((Op.memmove 1).input Cell.fresh) 2 0 3 shadow 3 = ⟨17, false, some 9⟩ := by decide
example : walk false ((Op.memset 257).input Cell.fresh) 2 0 3 shadow 3 = ⟨1, true, none⟩ := by decide

example : (SC.privateRegion 1 (2^65) (fun _ => true)).check
  ⟨2^64-1, .memset 1, 2⟩ = some (.ub .destination) := by decide
example : ({ region with writable := fun _ _ => false } : Policy).check
  ⟨2, .memcpy 1, 1⟩ = some (.ub .destination) := by decide
example : ({ region with access := fun _ _ _ => .raced } : Policy).check
  ⟨2, .memcpy 1, 1⟩ = some (.ub .race) := by decide
example : (SC.privateRegion 1 7 (· != 2)).check ⟨1, .memmove 2, 1⟩ = some .error := by decide
example : (SC.privateRegion 1 7 (· != 2)).check ⟨1, .memset 0, 2⟩ = some .error := by decide

def locked := SC.lockedPort 3 fun (_ : Nat) _ => region
def owned : SC.Joint Nat := (heap, ⟨fun k => if k = 3 then some 1 else none, ()⟩)
example : (locked.loop 0 ⟨2, .memcpy 1, 1⟩ owned).isNone = true := by decide
example : (locked.loop 1 ⟨2, .memcpy 1, 1⟩ owned).map Prod.fst = some (.ok 2) := by decide

open Silmaril.Isotope.LambdaSSA V2.X86

def set : SSA.Prim Mask.all := ⟨.memset, rfl⟩

-- The left summand is Sail's load/store/fence vocabulary.
example :
    letI := SSA.typing (MemOp.signature x86Config (by decide)) Mask.all
    Tm.HasType [Ty.base SSA.word, .base (SSA.middle .memset), .base SSA.word]
      (SSA.lower (Φ := MemOp x86Config) set 0 1 2) (.base SSA.word) :=
  SSA.hasType _ set rfl rfl rfl

example : (SSA.decode set (SSA.args .memset 1 0xffffffff 2)).map Subtype.val =
  some ⟨1, .memset (-1), 2⟩ := by decide
example : (SSA.decode set (SSA.args .memmove 1 1 2)).isNone = true := by decide
example : (SSA.decode set .unit).isNone = true := by decide

open Silmaril.Isotope.LambdaSSA.Semantics

def move : SSA.Prim Mask.all := ⟨.memmove, rfl⟩
def copy : SSA.Prim Mask.all := ⟨.memcpy, rfl⟩

-- The same three typed operands return the destination for a move
-- and have no normal continuation for a copy.
example (base : SSA.Instr (MemOp x86Config) Mem) :
    ∃ term, SSA.Iter.readback (SSA.Iter.call move) = some term ∧
      Tm.Eval (SSA.instr (attach Mask.all (SC.base Nat) port) 0 base)
        (SSA.Iter.env move.val 2 1 4) term heap (SSA.result 2)
        (walk true (.bytes 1) 2 0 4 heap) := by
  apply (SSA.Iter.call_iff (SC.base Nat) port base 0 move 2 1 4 ..).mpr
  exact ⟨rfl, rfl⟩

example (base : SSA.Instr (MemOp x86Config) Mem) (u : Mem)
    (v : Silmaril.Isotope.Value Silmaril.Sail.BitVec.Atom) :
    ¬ ∃ term, SSA.Iter.readback (SSA.Iter.call copy) = some term ∧
      Tm.Eval (SSA.instr (attach Mask.all (SC.base Nat) port) 0 base)
        (SSA.Iter.env copy.val 2 1 4) term heap v u := by
  intro run
  have eq := ((SSA.Iter.call_iff (SC.base Nat) port base 0 copy 2 1 4 ..).mp run).1
  change some (Outcome.ub .overlap, heap) = some (Outcome.ok 2, u) at eq
  cases eq

end Silmaril.Machine.MemInterface.V2.Sail.Bulk.Tests

namespace Silmaril.Machine.MemInterface.V2.Sail.Bulk

-- Check transitive dependencies, including the proofs behind the headers.
run_elab do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``combined, ``institution, ``reduct_id, ``reduct_comp, ``reduct_forget,
      ``reduct_attach, ``forget_attach, ``Compatible.spec_map, ``Compatible.forget_lift,
      ``valid_iff, ``check_ok, ``spec_ok, ``disjoint_iff, ``overlap_ub, ``truncation,
      ``inside, ``outside, ``zero_unchanged, ``paint_self, ``loop_eq_spec, ``replay,
      ``copy_via_move, ``move_via_copies, ``pieces_refine, ``SC.region_pieces,
      ``SC.execution_iff, ``SC.locked_replay, ``SSA.Iter.call_typed, ``SSA.Iter.call_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

end Silmaril.Machine.MemInterface.V2.Sail.Bulk
