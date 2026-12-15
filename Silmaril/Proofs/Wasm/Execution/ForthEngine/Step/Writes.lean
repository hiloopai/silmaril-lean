module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Effect
import Silmaril.Wasm.Execution.ForthEngine.Thms
import Silmaril.Wasm.Execution.Core.Properties
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Operand

/-! Freeze every destination and operand before committing the first Wasm store. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi out : MemInst} {im : Image} {args : List Cell} {ws : List Write} {idx : MemIdx}

theorem mem?_setMem (hm : s.mem? f idx = some (ma, mi)) (out : MemInst) :
    (s.setMem ma out).mem? f idx = some (ma, out) := by
  simp [Store.mem?, Option.bind_eq_some_iff] at hm
  obtain ⟨address, stored⟩ := hm
  have := (List.getElem?_eq_some_iff.mp stored).1
  simp [Store.mem?, address, Store.setMem, this]

theorem setMem_restore (hm : s.mem? f idx = some (ma, mi)) : s.setMem ma mi = s := by
  simp [Store.mem?, Option.bind_eq_some_iff] at hm
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp hm.2
  simp [Store.setMem]

theorem setMem_setMem (s : Store H) (ma : Nat) (first second : MemInst) :
    (s.setMem ma first).setMem ma second = s.setMem ma second := by
  simp [Store.setMem, List.set_set]

theorem prepare_eval
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hp : 1 ≤ mi.pages) (hmax : mi.pages ≤ 65536)
    (hl : ∀ q : Loc, q.fits mi.pages → Execution.Memory.load mi.bytes q.address 4 = some (im q))
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (hw : WritesSafe im args mi.pages ws) :
    EvalExpr P host s f (prepare ws) s f (prepared (snapshot im args ws)) := by
  induction ws with
  | nil => exact .refl
  | cons w ws ih =>
    obtain ⟨d, v⟩ := w
    obtain ⟨hd, hv⟩ := hw (d, v) (by simp)
    have h := ih (fun w mem => hw w (List.mem_cons_of_mem _ mem))
    have e := seq (seq h (dest_eval hm hp hmax hl ha hd)) (term_eval hm hp hmax hl ha hv)
    simpa [prepare, snapshot, prepared, List.append_assoc] using e

theorem snapshot_fits {pages : Nat} (hp : 1 ≤ pages) (hw : WritesSafe im args pages ws) :
    ∀ w ∈ snapshot im args ws, w.1.fits pages := by
  intro w mem
  obtain ⟨⟨d, t⟩, hd, rfl⟩ := List.mem_map.mp mem
  cases d with
  | hdr h => exact Loc.hdr_fits h hp
  | slot _ _ => exact (hw _ hd).1.2

private theorem store_step {q : Loc} {v : Cell} {bytes : ByteArray}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (haddr : (BitVec.ofNat 32 q.address).toNat = q.address)
    (he : Execution.Memory.store mi.bytes q.address (count := 4) v = some bytes) :
    Core.Step P host ⟨s, f, [constI32 (BitVec.ofNat 32 q.address), constI32 v, .plain store32]⟩
      ⟨s.setMem ma { mi with bytes }, f, []⟩ := by
  apply Core.Step.memory
  refine .storeIntVal (t := .i32) (a := .i32) (arg := ⟨2, 0⟩)
    (i := BitVec.ofNat 32 q.address) (c := v) hm ?_
  change Execution.Memory.store mi.bytes (BitVec.ofNat 32 q.address).toNat
    (count := 4) (v.setWidth 32) = some bytes
  rw [haddr]
  simpa using he

private theorem stores_steps {pairs : List (Loc × Cell)}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi))
    (ha : ∀ w ∈ pairs, (BitVec.ofNat 32 w.1.address).toNat = w.1.address)
    (he : writeMem mi pairs = some out) :
    Steps P host ⟨s, f, vals (prepared pairs) ++ expression (List.replicate pairs.length store32)⟩
      ⟨s.setMem ma out, f, []⟩ := by
  induction pairs generalizing s mi with
  | nil =>
    cases he
    rw [setMem_restore hm]
    exact .refl
  | cons w pairs ih =>
    obtain ⟨q, v⟩ := w
    simp [writeMem, Option.bind_eq_some_iff] at he
    obtain ⟨bytes, written, rest⟩ := he
    have head := store_step (P := P) (host := host) hm (ha (q, v) (by simp)) written
    have first := Steps.ctxtInstrs (vs := prepared pairs)
      (rest := expression (List.replicate pairs.length store32)) head.steps
    have tail := ih (mem?_setMem hm {mi with bytes}) (fun w mem => ha w (List.mem_cons_of_mem _ mem)) rest
    rw [setMem_setMem] at tail
    simp only [List.append_nil] at first
    have done := first.trans tail
    simpa [prepared, vals, expression, List.replicate_succ, List.append_assoc, Val.i32, Val.toAdmin,
      constI32] using done

theorem write_eval
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hp : 1 ≤ mi.pages) (hmax : mi.pages ≤ 65536)
    (hl : ∀ q : Loc, q.fits mi.pages → Execution.Memory.load mi.bytes q.address 4 = some (im q))
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (hw : WritesSafe im args mi.pages ws) (he : writeMem mi (snapshot im args ws) = some out) :
    EvalExpr P host s f (writeBody ws) (s.setMem ma out) f [.i32 0] := by
  have prep := prepare_eval (P := P) (host := host) hm hp hmax hl ha hw
  have writes := stores_steps (P := P) (host := host) hm
    (fun w mem => Loc.address_toNat hmax (snapshot_fits hp hw w mem)) he
  have len : (snapshot im args ws).length = ws.length := List.length_map ..
  rw [len] at writes
  exact pre (vs := []) (pre prep writes) .refl

end Silmaril.Wasm.Execution.ForthEngine.Step.Proofs
