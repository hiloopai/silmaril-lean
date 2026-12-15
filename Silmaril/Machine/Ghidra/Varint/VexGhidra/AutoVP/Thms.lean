module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP.Straight
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoVP.Program
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoVP.Allocate

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)

theorem block_correct (m : Mode) (l : Layout) (b : Raw.Block) (g : Guest) (s : State) :
    run m l b.types (code b) g [] s [] = execBlock m l b g s :=
  Proofs.block m l g b s

theorem program_correct (m : Mode) (bs : List Raw.Block) (l : Layout)
    (n pc : Nat) (g : Guest) (s : State) :
    execute m (bs.map lower) l n pc g s = Vex.execute m bs l n pc g s :=
  Proofs.program m bs l n pc g s

theorem pcode_correct_of (h : PCode.Task.allocation) (m : Mode) (bs : List Raw.Block)
    (l : Layout) (n pc : Nat) (g : Guest) (s : State) :
    PCode.execute (PCode.program m bs) l n pc g s = Vex.execute m bs l n pc g s :=
  Proofs.backend h m bs l n pc g s

theorem allocation_correct : PCode.Task.allocation := PCode.Proofs.allocation

theorem pcode_block_correct (m : Mode) (l : Layout) (b : Raw.Block) (g : Guest) (s : State) :
    PCode.walk l (PCode.compile m b) ⟨g,s,[]⟩ = execBlock m l b g s :=
  (allocation_correct m l b g s).trans (block_correct m l b g s)

theorem pcode_correct (m : Mode) (bs : List Raw.Block) (l : Layout)
    (n pc : Nat) (g : Guest) (s : State) :
    PCode.execute (PCode.program m bs) l n pc g s = Vex.execute m bs l n pc g s :=
  pcode_correct_of allocation_correct m bs l n pc g s

/-- Reuse the lowering with a different block terminator. -/
theorem body_correct (m : Mode) (l : Layout) (ts : List Nat) (ss : List Raw.Stmt)
    (k : Code) (hk : PCode.canonicalLiterals k) (g : Guest) (s : State) :
    PCode.walk l (PCode.allocate m ts (body ss k) [] []) ⟨g,s,[]⟩ = (do
      match ← execStmts m l ts ss g [] s with
      | .inr flow => return flow
      | .inl (h,t,u) => run m l ts k h t u []) :=
  (PCode.Proofs.simulate m l ts _ (PCode.Proofs.goodBody ss k hk) ⟨g,s,[]⟩ .nil .nil).trans
    (Proofs.statements m l ts g [] ss k s)

/-- Any reconstructed preimage with the same flat code has identical behavior. -/
theorem same_image (m : Mode) (a b : List Raw.Block)
    (h : PCode.program m a = PCode.program m b) (l : Layout)
    (n pc : Nat) (g : Guest) (s : State) :
    Vex.execute m a l n pc g s = Vex.execute m b l n pc g s := by
  rw [← pcode_correct, ← pcode_correct, h]

theorem inverse_correct (m : Mode) (image : List (Nat × List PCode.Op))
    (decoded : {bs : List Raw.Block // PCode.program m bs = image})
    (l : Layout) (n pc : Nat) (g : Guest) (s : State) :
    Vex.execute m decoded.val l n pc g s = PCode.execute image l n pc g s := by
  rw [← pcode_correct, decoded.property]

namespace PCode

/-- Arbitrary unique destination, including an aliased input. No control transfer. -/
theorem scalar_correct (l : Layout) (f : Frame) (off : Nat) (n : String)
    {as : List Node} {vs : List Value} (h : Zip (Operand f) as vs) :
    ScalarSpec f off (probe n as) (evalOp n vs) (straight l (scalarChunk off n as) f) :=
  Linear.alu l f off n h

theorem unique_write (f : Frame) (off w v : Nat) (b : w = 1 → v < 2) :
    ∃ h, f.write (uniqueAt off w) v = .ok h ∧ ScalarOutput f h off (w,v) :=
  ⟨_,rfl,Linear.output f off w v b⟩

theorem straight_walk (l : Layout) (ops rest : List Op) (f : Frame) :
    match straight l ops f with
    | .error e => walk l (ops ++ rest) f = .error e
    | .ok (some h) => walk l (ops ++ rest) f = walk l rest h
    | .ok none => True :=
  Proofs.follow l ops rest f
