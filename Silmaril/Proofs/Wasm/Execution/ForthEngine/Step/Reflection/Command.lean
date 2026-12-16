module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Reflection.Result
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Reflection.Inspect
import Silmaril.Wasm.Execution.ForthEngine.Step.Execution.Thms
import Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Operand.Thms
import Silmaril.Wasm.Execution.ForthEngine.Memory.Room.Thms
import Silmaril.Wasm.Abstract.HostCall.Thms

/-! Recover the selected plan and physical outcome of a resident command. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Proofs

open Core

variable {H : Type} {P : Numerics.Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi mid : MemInst} {im : Image} {args : List Cell} {ext : Expr}
  {need : Option Cell} {ws : List Write}

private theorem unchanged {st : Status} {plan : Plan}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (eff : Effect P ma mi im plan mi im st) :
    Reflects P host ⟨s, f, expression (answer st)⟩ (Denotes P host s f ma mi im ext plan) := by
  apply Reflects.of_forced (t := s) (g := f) (r := .values [.i32 st.code]) .refl
  simpa only [setMem_restore hm] using
    Denotes.ordinary (s := s) (f := f) (host := host) (ext := ext) eff

/-- Once capacity has been granted, the ordered commit is forced. The
destinations and payloads are all read from the pre-commit image. -/
private theorem commit_granted
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im)
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (grant : Reserve P ma mi need (some mid)) (hw : WritesSafe im args mid.pages ws) :
    Reflects P host ⟨s.setMem ma mid, f, expression (writeBody ws)⟩
      (Denotes P host s f ma mi im ext (.commit need (snapshot im args ws))) := by
  have rep := reserve_rep hr grant
  obtain ⟨out, written⟩ := writeMem_exists rep (snapshot_fits rep.positive hw)
  have pre := write_forced (P := P) (host := host) (vs := []) (rest := []) (mem?_setMem hm mid)
    rep.positive rep.limit (fun _ => rep.load) ha hw written
  simp only [List.append_nil, setMem_setMem] at pre
  apply Reflects.of_forced (r := .values [.i32 0]) pre
  exact .ordinary (.commit grant written)

private theorem commit_reflects {n : Option Term}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im)
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (safe : (Cmd.commit n ws).safe im args mi.pages) :
    Reflects P host ⟨s, f, expression ((Cmd.commit n ws).emit ext)⟩
      (Denotes P host s f ma mi im ext ((Cmd.commit n ws).plan im args)) := by
  cases n with
  | none =>
    have h := commit_granted (P := P) (host := host) (ext := ext) (need := none)
      hm hr ha (mid := mi) rfl safe
    rw [setMem_restore hm] at h
    exact h
  | some i =>
    intro t g code out run exit
    have index : Memory.NeedInv P host s f i.emit (i.eval im args) :=
      Memory.NeedInv.of_forced fun _ _ => term_forced hm hr.positive hr.limit (fun _ => hr.load) ha safe.1
    simp only [Cmd.emit, branch, expression, List.map_append] at run
    obtain ⟨mem, grant, tail⟩ := Memory.emit_inv (vs := []) index hm safe.2.1 hr.mem32 hr.limit
      (Abstract.labelExit_stuck exit) run
    have arm : Reflects P host ⟨Room.postStore s ma mem, f,
        expression (if Room.flag mem = 0 then writeBody ws else answer .allocation)⟩
        (Denotes P host s f ma mi im ext ((Cmd.commit (some i) ws).plan im args)) := by
      cases mem with
      | none =>
        exact unchanged hm (.fail (need := some (i.eval im args)) grant)
      | some next =>
        exact commit_granted hm hr ha (need := some (i.eval im args)) grant
          (grant.pages.symm ▸ safe.2.2)
    exact arm.select tail exit

theorem cmd_reflects {cmd : Cmd}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im)
    (ha : f.locals.take args.length = args.map (fun x => some (Val.i32 x)))
    (safe : cmd.safe im args mi.pages)
    (hx : ∀ id, cmd.plan im args = .external id → ResultExits P host 1 ⟨s, f, expression ext⟩) :
    Reflects P host ⟨s, f, expression (cmd.emit ext)⟩
      (Denotes P host s f ma mi im ext (cmd.plan im args)) := by
  induction cmd with
  | done st => exact unchanged hm (.done st)
  | commit => exact commit_reflects hm hr ha safe
  | external =>
    intro t g code out run exit
    obtain ⟨r, eq⟩ := hx _ rfl run exit
    change code = r.toAdmin at eq
    subst code
    exact ⟨r, rfl, .external run⟩
  | test op x y yes no iy ino =>
    apply Reflects.comparison (op := op) hm hr ha safe.1 safe.2.1
    simp only [Cmd.plan, Cmd.safe] at hx safe ⊢
    cases he : op.test (x.eval im args) (y.eval im args) <;> rw [he] at hx safe
    · exact ino safe.2.2 hx
    · exact iy safe.2.2 hx

theorem step_reflects {b : Bounds}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im)
    (live : Live im mi.pages) (hb : b.valid)
    (hx : ∀ id, stepPlan b im = .external id → ResultExits P host 1 ⟨s, f, expression ext⟩) :
    Reflects P host ⟨s, f, expression (stepBody b ext)⟩
      (Denotes P host s f ma mi im ext (stepPlan b im)) := by
  rw [← stepCmd_plan] at hx ⊢
  exact cmd_reflects hm hr rfl (step_safe live hb) hx

theorem basic_reflects {cmd : Basic} {b : Bounds}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im)
    (live : Live im mi.pages) (hb : b.valid)
    (ha : f.locals.take cmd.args.length = cmd.args.map (fun x => some (Val.i32 x)))
    (hx : ∀ id, cmd.action b im = .inl (.external id) → ResultExits P host 1 ⟨s, f, expression ext⟩) :
    Reflects P host ⟨s, f, expression (cmd.body b ext)⟩
      (cmd.denotes b P host s f ma mi im ext) := by
  cases cmd with
  | reset =>
    exact cmd_reflects (ext := ext) hm hr ha (reset_safe im mi.pages) (fun id h => hx id (congrArg Sum.inl h))
  | append w =>
    exact cmd_reflects (ext := ext) hm hr ha (append_safe hb w.1 w.2) (fun id h => hx id (congrArg Sum.inl h))
  | push x =>
    exact cmd_reflects (ext := ext) hm hr ha (push_safe hb x) (fun id h => hx id (congrArg Sum.inl h))
  | enter x =>
    exact cmd_reflects (ext := ext) hm hr ha (enter_safe im mi.pages x) (fun id h => hx id (congrArg Sum.inl h))
  | step => exact step_reflects hm hr live hb (fun id h => hx id (congrArg Sum.inl h))
  | depth => exact header_reflects .sp hm hr
  | pc => exact header_reflects .pc hm hr
  | peek => exact peek_reflects hm hr live ha

end Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Proofs
