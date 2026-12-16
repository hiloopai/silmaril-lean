module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Single.Invocation
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Single.Allocation
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Invariant.Thms

/-! Ordinary effects and read-only queries at the actual invocation boundary. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Single.Proofs

open Core Numerics SingleThreaded.Det

variable {H W : Type} {P : Profile} {host : HostSemantics H} {e : Engine}
  {view : Store H → W} {inv : Store H → Prop} {provider : Machine.Provider W Nat}
  {x y : State W} {s t : Store H} {mi : MemInst} {im : Image} {op : Step.Basic} {r : Result}

theorem source_length (src : basic P e provider x op y r) : ∀ vs, r = .values vs → vs.length = 1 := by
  obtain ⟨refuse, src⟩ := src
  split at src
  · obtain ⟨_, rfl⟩ := src
    simp
  · obtain ⟨_, sig, _, rfl⟩ := src
    cases sig <;> simp [Builtin.Source.result]

variable (hh : host = noHost ∨ HostOk host) (hb : e.bounds.valid)
  (ct : Contract P host e view inv provider) (rep : Rep e view inv x s)
  (hm : s.mems[e.ma]? = some mi) (h : Step.Resident e.bounds mi im x.vm)
  (pages : mi.pages = x.pages) (cap : mi.type.limits.max.map Fin.val = e.maxPages)

include hb ct rep hm h

theorem query_iff {v : Val} (pick : op.action e.bounds im = .inr v) :
    Session.Engine.invoked P host e.base s op t r ↔ t = s ∧ r = .values [v] := by
  rw [invoked_iff rep hb ct hm h]
  simp only [Step.Basic.denotes, pick]
  constructor
  · rintro ⟨_, _, eq, _, hr⟩
    exact ⟨eq, hr⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by simp, _, rfl, rfl, rfl⟩

omit hb ct rep hm in
theorem source_query {v : Val} (pick : op.action e.bounds im = .inr v) :
    basic P e provider x op y r ↔ y = x ∧ r = .values [v] := by
  have eq (refuse : Bool) := (Step.basic_query (env := e.env P x refuse) h.state h.fits v).mp pick
  simp [basic, eq]

include hh pages cap

omit hb pages in
private theorem ordinary_post {out : MemInst} {im' : Image} {p : Step.Plan} {st : Status}
    (eff : Step.Effect P e.ma mi im p out im' st) (post : Step.Resident e.bounds out im' y.vm)
    (count : out.pages = y.pages) (ready : y.ready = x.ready) (world : y.world = x.world)
    (run : Session.Engine.invoked P host e.base s op (s.setMem e.ma out) r) :
    Rep e view inv y (s.setMem e.ma out) := by
  obtain ⟨hi, vw⟩ := ct.memory out rep.invariant
  refine ⟨after hh rep run, ready.symm ▸ rep.linked.setMem e.ma out, rep.mem, ?_,
    vw.trans (rep.world.trans world.symm), hi⟩
  exact ⟨out, im', mem_at (Step.mem?_setMem (locate rep hm op) out), post, count,
    by rw [Step.effect_max h.memory eff, cap]⟩

theorem ordinary_forward {p : Step.Plan} (pick : op.action e.bounds im = .inl p)
    (ordinary : ∀ id, p ≠ .external id) (src : basic P e provider x op y r) :
    ∃ t, Session.Engine.invoked P host e.base s op t r ∧ Rep e view inv y t := by
  have len := source_length src
  obtain ⟨refuse, done⟩ := src
  have alloc := allocator h.memory cap P refuse
  have hn : (e.env P x refuse).need = Machine.space mi.pages (e.permit P mi.pages refuse) := by
    rw [pages]; rfl
  obtain ⟨c, ec, safe⟩ := Step.basic_safe h.live hb pick
  obtain ⟨out, im', st, eff, matchSpace⟩ := Step.effect_exists h.memory alloc safe (ec.symm ▸ ordinary)
  rw [ec] at eff matchSpace
  obtain ⟨q', eq, post, count⟩ := Step.basic_sound h hn pick eff matchSpace
  rw [eq] at done
  obtain ⟨ready, sig, handled, reply⟩ := done
  generalize dst : y.config = dest at handled
  cases handled
  have qEq : y.vm = q' := congrArg Machine.Config.state dst
  have pEq : y.pages = max x.pages (Memory.pagesFor q'.size) := congrArg Machine.Config.pages dst
  have wEq : y.world = x.world := congrArg Machine.Config.world dst
  have run : Session.Engine.invoked P host e.base s op (s.setMem e.ma out) r := by
    apply (invoked_iff rep hb ct hm h).mpr
    refine ⟨len, frame e op, ?_⟩
    rw [Step.Basic.denotes, pick, ← reply]
    exact .ordinary eff
  exact ⟨_, run, ordinary_post hh ct rep hm h cap eff (qEq.symm ▸ post)
    (by rw [count, pages, pEq]) ready wEq run⟩

theorem ordinary_backward {p : Step.Plan} (pick : op.action e.bounds im = .inl p)
    (ordinary : ∀ id, p ≠ .external id) (run : Session.Engine.invoked P host e.base s op t r) :
    ∃ y, basic P e provider x op y r ∧ Rep e view inv y t := by
  obtain ⟨_, g, eff⟩ := (invoked_iff rep hb ct hm h).mp run
  rw [Step.Basic.denotes, pick] at eff
  cases eff with
  | external => exact (ordinary _ rfl).elim
  | @ordinary _ out im' st eff =>
    obtain ⟨refuse, matchSpace⟩ := effect_selected h hb cap pick eff
    have hn : (e.env P x refuse).need = Machine.space mi.pages (e.permit P mi.pages refuse) := by
      rw [pages]; rfl
    obtain ⟨q', eq, post, count⟩ := Step.basic_sound h hn pick eff matchSpace
    let y : State W := ⟨q', max x.pages (Memory.pagesFor q'.size), x.ready, x.world⟩
    refine ⟨y, ?_, ordinary_post hh ct rep hm h cap eff post (by rw [count, pages]) rfl rfl run⟩
    refine ⟨refuse, ?_⟩
    rw [eq]
    exact ⟨rfl, .status st, .local _, rfl⟩

end Silmaril.Wasm.Execution.ForthEngine.Single.Proofs
