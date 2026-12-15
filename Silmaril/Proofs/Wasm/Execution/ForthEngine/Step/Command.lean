module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Execution.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Branch
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Memory
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Inspect
import Silmaril.Wasm.Execution.ForthEngine.Step.Thms

/-! Realize each abstract memory effect by a reduction of the emitted Core code. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H}
  {f g : Frame} {r : Result} {ext : Expr} {im im' : Image} {ma : Nat}
  {mi out : MemInst} {args : List Cell}

private theorem commit_eval {need : Option Term} {ws : List Write} {status : Status}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im)
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (safe : (Cmd.commit need ws).safe im args mi.pages)
    (h : Effect P ma mi im (.commit (need.map (Term.eval im args)) (snapshot im args ws))
      out im' status) :
    EvalExpr P host s f ((Cmd.commit need ws).emit ext) (s.setMem ma out) f [.i32 status.code] := by
  cases need with
  | none =>
    cases h with
    | fail refused => cases refused
    | commit granted written =>
      cases granted
      exact write_eval hm hr.positive hr.limit (fun _ => hr.load) ha safe written
  | some i =>
    have idx := term_eval (P := P) (host := host) hm hr.positive hr.limit (fun _ => hr.load)
      ha safe.1
    cases h with
    | fail refused =>
      have gate := Room.emit_eval idx hm safe.2.1 hr.mem32 hr.limit refused
      rw [setMem_restore hm]
      exact branch_steps (r := .values [.i32 Status.allocation.code]) gate .refl
    | commit granted written =>
      have mid := reserve_rep hr granted
      have pages := Room.Grant.pages granted
      have gate := Room.emit_eval idx hm safe.2.1 hr.mem32 hr.limit granted
      apply branch_steps (r := .values [.i32 0]) gate
      have writes := write_eval (P := P) (host := host) (mem?_setMem hm _)
        mid.positive mid.limit (fun _ => mid.load) ha (pages.symm ▸ safe.2.2) written
      rw [setMem_setMem] at writes
      exact writes

theorem cmd_steps {cmd : Cmd}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im)
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (safe : cmd.safe im args mi.pages)
    (h : Denotes P host s f ma mi im ext (cmd.plan im args) t g r) :
    Steps P host ⟨s, f, expression (cmd.emit ext)⟩ ⟨t, g, r.toAdmin⟩ := by
  induction cmd with
  | done status =>
    cases h with
    | ordinary eff =>
      cases eff
      rw [setMem_restore hm]
      exact .refl
  | commit need ws =>
    cases h with
    | ordinary eff => exact commit_eval hm hr ha safe eff
  | external =>
    cases h with
    | ordinary eff => cases eff
    | external path => exact path
  | test op x y yes no iy ino =>
    have guard := compare_eval (P := P) (host := host) op hm hr.positive hr.limit
      (fun _ => hr.load) ha safe.1 safe.2.1
    apply branch_steps guard
    simp only [Cmd.safe, Cmd.plan] at h safe
    cases he : op.test (x.eval im args) (y.eval im args) <;> rw [he] at h safe
    · exact ino safe.2.2 h
    · exact iy safe.2.2 h

theorem step_steps {b : Bounds}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im)
    (live : Live im mi.pages) (hb : b.valid)
    (h : Denotes P host s f ma mi im ext (stepPlan b im) t g r) :
    Steps P host ⟨s, f, expression (stepBody b ext)⟩ ⟨t, g, r.toAdmin⟩ := by
  rw [← stepCmd_plan] at h
  exact cmd_steps hm hr rfl (step_safe live hb) h

theorem basic_steps {cmd : Basic} {b : Bounds}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im)
    (live : Live im mi.pages) (hb : b.valid)
    (ha : f.locals.take cmd.args.length = cmd.args.map (fun x => some (Val.i32 x)))
    (h : cmd.denotes b P host s f ma mi im ext t g r) :
    Steps P host ⟨s, f, expression (cmd.body b ext)⟩ ⟨t, g, r.toAdmin⟩ := by
  cases cmd with
  | reset => exact cmd_steps (ext := ext) hm hr ha (reset_safe im mi.pages) h
  | append w => exact cmd_steps (ext := ext) hm hr ha (append_safe hb w.1 w.2) h
  | push x => exact cmd_steps (ext := ext) hm hr ha (push_safe hb x) h
  | enter x => exact cmd_steps (ext := ext) hm hr ha (enter_safe im mi.pages x) h
  | step => exact step_steps hm hr live hb h
  | depth => obtain ⟨rfl, rfl, rfl⟩ := h; exact depth_eval hm hr
  | pc => obtain ⟨rfl, rfl, rfl⟩ := h; exact pc_eval hm hr
  | peek i => obtain ⟨rfl, rfl, rfl⟩ := h; exact peek_eval hm hr live ha

end Silmaril.Wasm.Execution.ForthEngine.Step.Proofs
