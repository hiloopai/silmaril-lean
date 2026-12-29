module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Single.Invocation
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Single.Allocation
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Single.Provider
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Allocation

/-! The installed builtin branch, including local preflight errors and abrupt replies. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Single.Proofs

open Core Numerics SingleThreaded.Det

variable {H W : Type} {P : Profile} {host : HostSemantics H} {e : Engine}
  {view : Store H → W} {inv : Store H → Prop} {provider : Machine.Provider W Nat}
  {x y : State W} {s t : Store H} {mi : MemInst} {im : Image} {op : Step.Basic} {r : Result}

open Builtin.Source (Executes requested)

variable {id : Cell} (hh : host = noHost ∨ HostOk host) (hb : e.bounds.valid)
  (ct : Contract P host e view inv provider) (rep : Rep e view inv x s)
  (hm : s.mems[e.ma]? = some mi) (h : Step.Resident e.bounds mi im x.vm)
  (pages : mi.pages = x.pages) (cap : mi.type.limits.max.map Fin.val = e.maxPages)
  (ext : Step.stepPlan e.bounds im = .external id)

include hb ct rep hm h ext

private theorem builtin_iff :
    Session.Engine.invoked P host e.base s .step t r ↔
      ∃ g q' count, Executes P host s (frame e .step) e.ma mi e.bounds e.words x.ready
        x.vm id t g q' count r := by
  rw [invoked_iff rep hb ct hm h]
  simp only [Step.Basic.denotes, Step.Basic.action, ext]
  constructor
  · rintro ⟨_, g, effect⟩
    cases effect with
    | ordinary impossible => cases impossible
    | external steps =>
      obtain ⟨q', count, run⟩ := (Builtin.Source.steps_iff (locate rep hm .step) h.memory
        h.live hb h.state h.fits ext (scratch e) rep.linked (conforms ct rep.invariant x.ready)).mp steps
      exact ⟨g, q', count, run⟩
  · rintro ⟨g, q', count, run⟩
    have path := Builtin.Source.steps (locate rep hm .step) h.memory h.live hb h.state h.fits
      ext (scratch e) rep.linked run
    refine ⟨?_, g, .external path⟩
    obtain ⟨_, sig, _, _, rfl⟩ := run
    cases sig <;> simp [Builtin.Source.result]

include hh cap
omit ct ext in
private theorem builtin_post {g : Frame} (same : y.ready = x.ready) (world : view t = y.world)
    (hi : inv t) (run : Session.Engine.invoked P host e.base s .step t r)
    (raw : Executes P host s (frame e .step) e.ma mi e.bounds e.words x.ready
      x.vm id t g y.vm y.pages r) : Rep e view inv y t := by
  have post := raw.preserves hb h.state h.fits (locate rep hm .step) h.memory h.live rep.linked
  obtain ⟨next, im', mem, maximum, count, physical, live, logical⟩ := post.memory
  refine ⟨after hh rep run, same.symm ▸ post.linked, rep.mem, ?_, world, hi⟩
  exact ⟨next, im', mem_at mem,
    ⟨physical, logical, post.fits, (logical.live_iff post.fits _).mp (count.symm ▸ live)⟩,
    count, by rw [maximum, cap]⟩

include pages

omit hh ct rep hm cap in
private theorem builtin_action {out : Option MemInst} {refuse : Bool}
    (agree : out.isSome = Step.accepted mi.pages (e.permit P mi.pages refuse)
      (requested e.bounds e.words x.ready x.vm id)) :
    Step.Basic.step.source e.bounds (e.env P x refuse) x.vm =
      .inl (Machine.dispatch e.bounds (Builtin.Source.env e.words x.ready mi out) x.vm .builtin id) := by
  have src := (Step.basic_external (op := .step) (env := e.env P x refuse)
    h.state h.fits (congrArg Sum.inl ext)).2
  rw [Builtin.Source.dispatch_eq hb agree, pages]
  exact src

theorem builtin_forward (src : basic P e provider x .step y r) :
    ∃ t, Session.Engine.invoked P host e.base s .step t r ∧ Rep e view inv y t := by
  obtain ⟨refuse, handled⟩ := src
  obtain ⟨out, res, agree⟩ := Builtin.Source.reserve_of_allocator (ws := e.words) (ready := x.ready)
    (q := x.vm) (id := id) hb (allocator h.memory cap P refuse)
  rw [builtin_action hb h pages ext agree] at handled
  obtain ⟨same, sig, handled, result⟩ := handled
  let R (w : W) (u : Store H × Frame) := inv u.1 ∧ view u.1 = w
  obtain ⟨⟨t, g⟩, actual, hi, vw⟩ := transport (p' := Builtin.Source.Provider P host e.ma (out.getD mi) x.vm)
    (v := (s, frame e .step)) handled R ⟨rep.invariant, rep.world⟩
    (fun _ issued _ _ len call => provider_forward ct rep hb h res (dispatch_pre issued) len call)
  have raw : Executes P host s (frame e .step) e.ma mi e.bounds e.words x.ready
      x.vm id t g y.vm y.pages r :=
    ⟨out, sig, res, by rw [pages]; exact actual, result⟩
  have run := (builtin_iff hb ct rep hm h ext).mpr ⟨g, y.vm, y.pages, raw⟩
  exact ⟨t, run, builtin_post hh hb rep hm h cap same vw hi run raw⟩

theorem builtin_backward (run : Session.Engine.invoked P host e.base s .step t r) :
    ∃ y, basic P e provider x .step y r ∧ Rep e view inv y t := by
  obtain ⟨g, q', count, raw⟩ := (builtin_iff hb ct rep hm h ext).mp run
  have original := raw
  obtain ⟨out, sig, res, actual, result⟩ := raw
  have agree := reserve_selected h.memory cap (fun _ hi => Builtin.Source.requested_lt hb hi) res
  let R (u : Store H × Frame) (w : W) := inv u.1 ∧ view u.1 = w
  obtain ⟨w, handled, hi, vw⟩ := transport (p' := provider) (v := x.world) actual R
    ⟨rep.invariant, rep.world⟩ (by
      intro req issued u reply _ call
      obtain ⟨valid, use⟩ := provider_backward ct rep (dispatch_pre issued) call
      exact ⟨view u.1, use, valid, rfl⟩)
  let y : State W := ⟨q', count, x.ready, w⟩
  refine ⟨y, ⟨out.isNone, ?_⟩, builtin_post hh hb rep hm h cap rfl vw hi run original⟩
  rw [builtin_action hb h pages ext agree]
  rw [pages] at handled
  exact ⟨rfl, sig, handled, result⟩

end Silmaril.Wasm.Execution.ForthEngine.Single.Proofs
