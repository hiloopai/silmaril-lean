module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Effect
public import Silmaril.Wasm.Execution.ForthEngine.Step.Command
public import Silmaril.Wasm.Execution.ForthEngine.Room.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Operand
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Safety
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Dispatch
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Writes

/-! # Correctness of the resident interpreter's Core instruction sequences -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step

section Operands

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {args : List Cell}

/-- An accessible operand evaluates to its image value, preserving the store and frame. -/
theorem term_eval {t : Term}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hp : 1 ≤ mi.pages) (hmax : mi.pages ≤ 65536)
    (hl : ∀ q : Loc, q.fits mi.pages → Execution.Memory.load mi.bytes q.address 4 = some (im q))
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (safe : t.safe im args mi.pages) :
    EvalExpr P host s f t.emit s f [.i32 (t.eval im args)] :=
  Proofs.term_eval hm hp hmax hl ha safe

/-- The comparison yields the Wasm boolean (1 or 0) for the specified relation. -/
theorem compare_eval (op : Rel) {x y : Term}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hp : 1 ≤ mi.pages) (hmax : mi.pages ≤ 65536)
    (hl : ∀ q : Loc, q.fits mi.pages → Execution.Memory.load mi.bytes q.address 4 = some (im q))
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (hx : x.safe im args mi.pages) (hy : y.safe im args mi.pages) :
    EvalExpr P host s f (compare op x y) s f
      [.i32 (bool32 (op.test (x.eval im args) (y.eval im args)))] :=
  Proofs.compare_eval op hm hp hmax hl ha hx hy

/-- A checked destination evaluates to its byte address in memory zero. -/
theorem dest_eval {t : Dest}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hp : 1 ≤ mi.pages) (hmax : mi.pages ≤ 65536)
    (hl : ∀ q : Loc, q.fits mi.pages → Execution.Memory.load mi.bytes q.address 4 = some (im q))
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (safe : t.safe im args mi.pages) :
    EvalExpr P host s f t.emit s f [.i32 (BitVec.ofNat 32 (t.eval im args).address)] :=
  Proofs.dest_eval hm hp hmax hl ha safe

end Operands

section Safety

variable {im : Image} {pages : Nat} {b : Bounds}

/-- Every selected ordinary leaf uses accessible operands. A request for
space checks the logical bound first. External code has a separate contract. -/
theorem step_safe (live : Live im pages) (hb : b.valid) :
    (stepCmd b).safe im [] pages :=
  Proofs.step_safe live hb

theorem reset_safe (im : Image) (pages : Nat) : resetCmd.safe im [] pages :=
  Proofs.reset_safe im pages

theorem append_safe (hb : b.valid) (op arg : Cell) : (appendCmd b).safe im [op, arg] pages :=
  Proofs.append_safe hb op arg

theorem push_safe (hb : b.valid) (x : Cell) : (pushCmd b).safe im [x] pages :=
  Proofs.push_safe hb x

theorem enter_safe (im : Image) (pages : Nat) (dest : Cell) : enterCmd.safe im [dest] pages :=
  Proofs.enter_safe im pages dest

/-- A top-relative index strictly below the current depth addresses a live cell. -/
theorem peek_safe (live : Live im pages) {i : Cell} (hi : i.toNat < (im (.hdr .sp)).toNat) :
    peekCell.safe im [i] pages :=
  Proofs.peek_safe live hi

end Safety

/-! ## Opcode dispatch and live counts -/

section Dispatch

/-- The emitted search tree agrees with the list decoder on every i32 tag,
including all unsupported tags. -/
theorem choices_pick (tag : Cell) : choices.pick tag = Op.decode tag :=
  Proofs.choices_pick tag

theorem stepCmd_plan (b : Bounds) (im : Image) : (stepCmd b).plan im [] = stepPlan b im :=
  Proofs.stepCmd_plan b im

variable {im : Image} {pages : Nat} {b : Bounds} {args : List Cell}
  {need : Option Cell} {ws : List (Loc × Cell)}

theorem Live.mono {larger : Nat} (live : Live im pages) (h : pages ≤ larger) : Live im larger := by
  have inc := Nat.mul_le_mul_right 4096 h
  exact ⟨live.code.trans_le inc, live.data.trans_le inc, live.returns.trans_le inc⟩

/-- Here `pages` includes any growth granted before writing. PC validity is
checked on the next fetch. External calls have a separate preservation obligation. -/
theorem stepPlan_live (live : Live im pages) (h : stepPlan b im = .commit need ws)
    (space : ∀ i, need = some i → Room.required i ≤ pages) :
    Live (applyWrites im ws) pages :=
  Proofs.stepPlan_live live h space

theorem appendCmd_live (live : Live im pages) (h : (appendCmd b).plan im args = .commit need ws)
    (space : ∀ i, need = some i → Room.required i ≤ pages) :
    Live (applyWrites im ws) pages :=
  Proofs.appendCmd_live live h space

theorem pushCmd_live (live : Live im pages) (h : (pushCmd b).plan im args = .commit need ws)
    (space : ∀ i, need = some i → Room.required i ≤ pages) :
    Live (applyWrites im ws) pages :=
  Proofs.pushCmd_live live h space

theorem resetCmd_live (live : Live im pages) (h : resetCmd.plan im args = .commit need ws) :
    Live (applyWrites im ws) pages :=
  Proofs.resetCmd_live live h

theorem enterCmd_live (live : Live im pages) (h : enterCmd.plan im args = .commit need ws) :
    Live (applyWrites im ws) pages :=
  Proofs.enterCmd_live live h

end Dispatch

section Writes

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi out : MemInst} {im : Image} {args : List Cell} {ws : List Write} {idx : MemIdx}

theorem mem?_setMem (hm : s.mem? f idx = some (ma, mi)) (out : MemInst) :
    (s.setMem ma out).mem? f idx = some (ma, out) :=
  Proofs.mem?_setMem hm out

theorem setMem_restore (hm : s.mem? f idx = some (ma, mi)) : s.setMem ma mi = s :=
  Proofs.setMem_restore hm

theorem setMem_setMem (s : Store H) (ma : Nat) (first second : MemInst) :
    (s.setMem ma first).setMem ma second = s.setMem ma second :=
  Proofs.setMem_setMem s ma first second

/-- Freeze all destinations and values on the operand stack in reverse
commit order. Even if a later operand aliases an earlier destination, it
observes the original byte image. -/
theorem prepare_eval
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hp : 1 ≤ mi.pages) (hmax : mi.pages ≤ 65536)
    (hl : ∀ q : Loc, q.fits mi.pages → Execution.Memory.load mi.bytes q.address 4 = some (im q))
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (hw : WritesSafe im args mi.pages ws) :
    EvalExpr P host s f (prepare ws) s f (prepared (snapshot im args ws)) :=
  Proofs.prepare_eval hm hp hmax hl ha hw

/-- Every destination in a safe snapshot fits in the allocated memory. -/
theorem snapshot_fits {pages : Nat} (hp : 1 ≤ pages) (hw : WritesSafe im args pages ws) :
    ∀ w ∈ snapshot im args ws, w.1.fits pages :=
  Proofs.snapshot_fits hp hw

/-- The prepared stores commit in list order and return status zero.
Only memory at the resolved address is replaced. -/
theorem write_eval
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hp : 1 ≤ mi.pages) (hmax : mi.pages ≤ 65536)
    (hl : ∀ q : Loc, q.fits mi.pages → Execution.Memory.load mi.bytes q.address 4 = some (im q))
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (hw : WritesSafe im args mi.pages ws) (he : writeMem mi (snapshot im args ws) = some out) :
    EvalExpr P host s f (writeBody ws) (s.setMem ma out) f [.i32 0] :=
  Proofs.write_eval hm hp hmax hl ha hw he

end Writes

end Silmaril.Wasm.Execution.ForthEngine.Step
