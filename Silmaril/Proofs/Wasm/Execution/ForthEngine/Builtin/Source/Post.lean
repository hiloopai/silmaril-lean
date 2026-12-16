module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Relation
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Source.Slice
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Commit.Thms
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Preservation
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Invariant.Thms
import Silmaril.Wasm.Execution.ForthEngine.Step.Thms

/-! Re-establish the current-store and list-machine invariants after each outcome. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {f g : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {b : Bounds} {ws : Words.Table} {registered ready : Bool}
  {q q' : Machine.State} {id : Cell} {pages : Nat} {r : Result}

private theorem committed {sig : Words.Signature} {ys : List Cell}
    (h : Machine.Rep im q) (hf : Machine.Fits b q) (live : Step.Live im mi.pages)
    (hp : sig.inputs ≤ q.data.length) (cap : q.data.length - sig.inputs + sig.outputs ≤ b.data.toNat)
    (len : ys.length = sig.outputs) :
    let req := request q id sig
    let q' := Machine.commit q req ys.reverse
    Machine.Rep (Commit.image im sig ys) q' ∧ Machine.Fits b q' ∧
      Step.Live (Commit.image im sig ys) ((Machine.Action.external req).pagesAfter mi.pages) := by
  have rep := replaced (id := id) h hp cap len
  have fits : Machine.Fits b (Machine.commit q (request q id sig) ys.reverse) := by
    refine ⟨hf.1, ?_, hf.2.2⟩
    simpa [Machine.commit, Machine.State.next, request, len, Nat.add_comm] using cap
  have old := (h.live_iff hf _).mp live
  refine ⟨rep, fits, (rep.live_iff fits _).mpr ?_⟩
  simp only [Machine.State.size, Machine.Action.pagesAfter, Machine.commit, Machine.State.next,
    request, List.length_append, List.length_reverse, List.length_drop, len, Memory.pagesFor] at *
  omega

/-- Extract the frame-independent byte-store conclusion by putting
the specified memory in a minimal one-memory instance. -/
private theorem commit_total {sig : Words.Signature} {ys : List Cell}
    (rep : Memory.Rep mi im) (len : ys.length = sig.outputs)
    (slots : ∀ j < max sig.inputs sig.outputs,
      (Loc.slot .data (im (.hdr .sp) - BitVec.ofNat 32 sig.inputs + BitVec.ofNat 32 j)).fits mi.pages) :
    ∃ m, Commit.mem? im sig ys mi = some m ∧ m.type = mi.type ∧ m.pages = mi.pages ∧
      Memory.Rep m (Commit.image im sig ys) := by
  let store : Store Nat := { mems := [mi] }
  let frame : Frame := { module := { mems := [0] }, locals := [some (.i32 0)] }
  have hm : store.mem? frame ⟨0⟩ = some (0, mi) := rfl
  obtain ⟨m, eq, ty, ps, mr, _⟩ :=
    Commit.steps (P := .deterministic (fun _ _ _ _ => false)) (host := fun _ _ _ _ => False)
      hm rep (Nat.zero_lt_succ 0)
      (fun j hj => slots j ((len ▸ hj).trans_le (Nat.le_max_right _ _))) len
  exact ⟨m, eq, ty, ps, mr⟩

theorem write_total {out : Option MemInst} {req : Machine.Request} {ys : List Cell}
    (hb : b.valid) (h : Machine.Rep im q) (hf : Machine.Fits b q)
    (rep : Memory.Rep mi im) (live : Step.Live im mi.pages)
    (reserve : Step.Reserve P ma mi (requested b ws ready q id) out)
    (pre : Machine.preflight b (env ws ready mi out) q id = .ok req)
    (len : ys.length = req.outputs) :
    ∃ next m, out = some next ∧ written q req.args ys next = some m := by
  obtain ⟨decision, hd, rfl⟩ := backward reserve
  have chosen := (forward hb hd).2
  simp only [Machine.dispatch, pre] at chosen
  cases decision with
  | stop _ => cases chosen
  | call d next =>
    rw [← h.spNat hf] at hd
    obtain ⟨inputs, capacity, grant⟩ := granted hd
    obtain ⟨post, _, _, slots⟩ := reservation rep live inputs capacity grant
    rw [h.spNat hf] at inputs
    have reqEq : req = request q id d.sig := Machine.Action.external.inj chosen
    subst req
    change ys.length = d.sig.outputs at len
    obtain ⟨m, eq, _⟩ := commit_total post len slots
    exact ⟨next, m, rfl, (written_eq h inputs len next).trans eq⟩

theorem of_values {next : MemInst} {req : Machine.Request} {ys : List Cell}
    (hb : b.valid) (h : Machine.Rep im q) (hf : Machine.Fits b q)
    (rep : Memory.Rep mi im) (live : Step.Live im mi.pages)
    (reserve : Step.Reserve P ma mi (requested b ws ready q id) (some next))
    (pre : Machine.preflight b (env ws ready mi (some next)) q id = .ok req)
    (run : returns P host (s.setMem ma next) f req.id req.args t (.values (Words.operands ys)))
    (len : ys.length = req.outputs) :
    ∃ m, Executes P host s f ma mi b ws ready q id (t.setMem ma m) (Write.applyFrame f ys)
      (Machine.commit q req ys.reverse) ((Machine.Action.external req).pagesAfter mi.pages)
      (.values [.i32 0]) := by
  obtain ⟨_, m, eq, hw⟩ := write_total hb h hf rep live reserve pre len
  cases eq
  refine ⟨m, _, .status .ok, reserve, ?_, rfl⟩
  simp only [Machine.dispatch, pre]
  exact .values (.values run hw) (List.length_reverse.trans len)

theorem preserves (hb : b.valid) (h : Machine.Rep im q) (hf : Machine.Fits b q)
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im) (live : Step.Live im mi.pages)
    (link : Linked s f.module ws registered ready)
    (run : Executes P host s f ma mi b ws ready q id t g q' pages r) :
    Post b ws registered ready s f ma mi t g q' pages := by
  obtain ⟨out, signal, reserve, hs, _⟩ := run
  obtain ⟨decision, hd, rfl⟩ := backward reserve
  rw [(forward hb hd).2] at hs
  cases decision with
  | stop st =>
    cases hs
    simp only [Machine.Action.pagesAfter, Nat.max_eq_left ((h.live_iff hf _).mp live)]
    exact ⟨List.prefix_refl _, fun _ _ => rfl, rfl, rfl, link, hf, mi, im, hm, rfl, rfl, rep, live, h⟩
  | call d next =>
    rw [← h.spNat hf] at hd
    obtain ⟨inputs, capacity, grant⟩ := granted hd
    obtain ⟨post, limit, size, slots⟩ := reservation rep live inputs capacity grant
    rw [h.spNat hf] at inputs capacity size
    let req := request q id d.sig
    let count := (Machine.Action.external req).pagesAfter mi.pages
    have count_eq : next.pages = count := by
      simpa [count, req, request, Machine.Action.pagesAfter] using size
    have mem := Step.mem?_setMem hm next
    have kept {u : Store H} (frame : Words.Preserves f.module (s.setMem ma next) u) :
        Post b ws registered ready s f ma mi u f q count := by
      have space := ((h.live_iff hf _).mp live).trans (Nat.le_max_left mi.pages
        (Memory.pagesFor (req.rest.length + req.outputs)))
      exact ⟨frame.funcs, frame.tables, rfl, rfl, (link.setMem ma next).preserved frame, hf,
        next, im, Invoke.returned_mem mem frame, limit, count_eq, post, (h.live_iff hf _).mpr space, h⟩
    cases hs with
    | trap ret =>
      cases ret with | trap run => obtain ⟨_, _, _, frame⟩ := run; exact kept frame
    | thrown ret =>
      cases ret with | thrown run => obtain ⟨_, _, _, frame⟩ := run; exact kept frame
    | values ret ar =>
      cases ret with
      | @values _ u _ _ _ ys mm run write =>
        obtain ⟨_, _, _, frame⟩ := run
        have len : ys.length = d.sig.outputs := by simpa [request] using ar
        rw [written_eq h inputs len] at write
        have ih := Invoke.returned_mem mem frame
        obtain ⟨m, eq, ty, ps, mr⟩ := commit_total post len slots
        have same : m = mm := Option.some.inj (eq.symm.trans write)
        subst m
        obtain ⟨mq, fit, ml⟩ := committed (id := id) h hf live inputs capacity len
        have written_mem := Step.mem?_setMem ih mm
        have final : (u.setMem ma mm).mem? (Write.applyFrame f ys) ⟨0⟩ = some (ma, mm) := by
          simpa only [Store.mem?, Write.applyFrame_module] using written_mem
        exact ⟨frame.funcs, frame.tables, Write.applyFrame_module f ys, Write.applyFrame_length f ys,
          ((link.setMem ma next).preserved frame).setMem ma mm, fit,
          mm, _, final, by rw [ty, limit], ps.trans count_eq, mr, ml, mq⟩

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Proofs
