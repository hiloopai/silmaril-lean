module

public import Silmaril.Wasm.Execution.ForthEngine.Single.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Step.Correspondence.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Core
import Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Thms
import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Loops
import Silmaril.Wasm.Execution.Core.Entry.Invocation.Thms
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Invariant.Thms
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Read.Thms
import Silmaril.Wasm.Execution.ForthEngine.Module.Thms

/-! Remove the invocation frame and reflect the whole installed body. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Single.Proofs

open Core Numerics SingleThreaded.Det

variable {H W : Type} {P : Profile} {host : HostSemantics H} {e : Engine}
  {view : Store H → W} {inv : Store H → Prop} {provider : Machine.Provider W Nat}
  {x y : State W} {s t : Store H} {mi : MemInst} {im : Image} {op : Step.Basic}
  {r : Result} {g : Frame}

abbrev frame (e : Engine) (op : Step.Basic) : Frame :=
  Frame.forCall e.instance_ (op.args.map Val.i32) (e.bodies (exportOf op)).locals

abbrev adapter (e : Engine) : Expr := Builtin.body e.bounds e.words e.registered

theorem locate (old : Rep e view inv x s) (atMem : s.mems[e.ma]? = some mi) (op : Step.Basic) :
    s.mem? (frame e op) ⟨0⟩ = some (e.ma, mi) := by
  simp [Store.mem?, frame, Frame.forCall, show (⟨0⟩ : MemIdx).toNat = 0 from rfl, old.mem, atMem]

theorem mem_at (h : t.mem? g ⟨0⟩ = some (e.ma, mi)) : t.mems[e.ma]? = some mi := by
  simp [Store.mem?, Option.bind_eq_some_iff] at h
  exact h.2

theorem after (hh : host = noHost ∨ HostOk host) (rep : Rep e view inv x s)
    (run : Session.Engine.invoked P host e.base s op t r) :
    Session.Engine.Resident e.instance_ e.words.length e.base e.bodies t :=
  rep.resident.after hh ((Session.Engine.basic_iff rep.resident.installed).mpr ⟨r, run, rfl⟩)

theorem conforms (ct : Contract P host e view inv provider) (hi : inv s) (ready : Bool) :
    Builtin.Conforms P host s (frame e .step) e.ma mi im e.bounds e.words ready := by
  intro d next addr check bound t raw run
  have lookup := (Builtin.check_call check).1
  unfold Builtin.lookup at lookup
  split at lookup
  · let xs := (Builtin.Read.cells (im (.hdr .sp) - BitVec.ofNat 32 d.sig.inputs) im d.sig.inputs).reverse
    have len : xs.length = d.sig.inputs := by simp [xs]
    exact (ct.backward (ct.memory next hi).1 lookup bound len run).2.1
  · cases lookup

private theorem body (e : Engine) (op : Step.Basic) :
    (e.bodies (exportOf op)).code = op.body e.bounds (adapter e) := by cases op <;> rfl

private theorem argc (op : Step.Basic) :
    (op.args.map Val.i32).length = (Validation.Ty.ofList ((exportOf op).params.map Validation.liftVal)).length := by
  cases op <;> rfl

private theorem locals (e : Engine) (op : Step.Basic) :
    (frame e op).locals.take op.args.length = op.args.map (fun x => some (Val.i32 x)) := by
  cases op <;> rfl

theorem scratch (e : Engine) : 0 < (frame e .step).locals.length := Nat.zero_lt_one

theorem invoked_iff (rep : Rep e view inv x s) (hb : e.bounds.valid)
    (ct : Contract P host e view inv provider)
    (hm : s.mems[e.ma]? = some mi) (h : Step.Resident e.bounds mi im x.vm) :
    Session.Engine.invoked P host e.base s op t r ↔
      (∀ vs, r = .values vs → vs.length = 1) ∧
        ∃ g, op.denotes e.bounds P host s (frame e op) e.ma mi im (adapter e) t g r := by
  have hx : ∀ id, op.action e.bounds im = .inl (.external id) →
      ResultExits P host 1 ⟨s, frame e op, expression (adapter e)⟩ := by
    intro id ext
    obtain ⟨rfl, _⟩ := (Step.basic_external_iff h.state h.fits id).mp ext
    exact Builtin.Source.exits (locate rep hm .step) h.memory h.live hb h.state h.fits
      (Sum.inl.inj ext) (scratch e) rep.linked (conforms ct rep.invariant x.ready)
  have exits : ResultExits P host 1 ⟨s, frame e op, expression (op.body e.bounds (adapter e))⟩ :=
    Step.Reflection.basic_exits (locate rep hm op) h.memory h.live hb (locals e op) hx
  rw [← body] at exits
  have eq := Entry.Invocation.invoke_result_iff (dest := ⟨t, {}, r.toAdmin⟩) (r := r)
    (rep.resident.installed.atFunc (exportOf op)) rfl (exportOf op).expand (argc op) exits
  unfold Session.Engine.invoked
  rw [eq]
  simp only [true_and]
  change (_ ∧ ∃ g, Steps P host ⟨s, frame e op, expression (e.bodies (exportOf op)).code⟩
    ⟨t, g, r.toAdmin⟩) ↔ _
  rw [body]
  simp only [Step.Reflection.basic_iff (locate rep hm op) h.memory h.live hb (locals e op) hx]
  rfl

end Silmaril.Wasm.Execution.ForthEngine.Single.Proofs
