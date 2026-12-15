module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Preflight
public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Invariant.Thms
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Guard.Room.Thms
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Thms
import Silmaril.Wasm.Execution.ForthEngine.Step.Thms

/-! Compose reservation and the invocation in the reserved store. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Proofs

open Core Numerics
variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma a : Nat} {mi : MemInst} {im : Image} {b : Bounds} {ws : Words.Table}
  {registered ready : Bool} {d : Words.Descriptor}

variable (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im) (live : Step.Live im mi.pages)
  (local0 : 0 < f.locals.length) (linked : Linked s f.module ws registered ready)
  (word : lookup ws ready (selector im) = some d)
  (inp : d.sig.inputs ≤ (im (.hdr .sp)).toNat)
  (cap : (im (.hdr .sp)).toNat - d.sig.inputs + d.sig.outputs ≤ b.data.toNat)

include hm rep live local0 linked word inp cap

private theorem granted {next : MemInst} (hx : f.module.funcs[(selector im).toNat]? = some a)
    (hg : Step.Reserve P ma mi (need (im (.hdr .sp)).toNat d.sig) (some next)) :
    Matches P host (Conforms P host s f ma mi im b ws ready) (s.setMem ma next) f
      (invokeWord registered (selector im).toNat d.sig)
      (Invoke.Effect P host (s.setMem ma next) f ma next im a d.sig) := by
  have chk : check P ma mi im b ws ready (.call d next) := by
    rw [check, word]
    exact .granted inp cap hg
  cases ready with
  | false => simp [lookup] at word
  | true =>
    change ws[(selector im).toNat]? = some d at word
    have hi := (List.getElem?_eq_some_iff.mp word).1
    have link := linked.setMem ma next
    obtain ⟨a', addr, bound⟩ := link.installed _ _ word
    cases Option.some.inj (hx.symm.trans addr)
    have reg := fun h => And.intro (link.table h) (link.types h _ _ word)
    obtain ⟨rep', _, _, fits⟩ := reservation rep live inp cap hg
    have mem := Step.mem?_setMem hm next
    exact ⟨fun h => Invoke.steps mem rep' local0 fits hx bound hi link.size reg h,
      fun q _ _ _ run => (Invoke.steps_iff mem rep' local0 fits hx bound hi link.size reg
        (q _ _ _ chk hx)).mp run,
      fun q => Invoke.exits mem rep' local0 fits hx bound hi link.size reg (q _ _ _ chk hx)⟩

/-- The non-increasing path uses the old memory without asking the oracle. -/
theorem no_growth (hx : f.module.funcs[(selector im).toNat]? = some a)
    (inc : ¬d.sig.inputs < d.sig.outputs) :
    models P host s f ma mi im b ws ready (invokeWord registered (selector im).toNat d.sig) := by
  have hg : Step.Reserve P ma mi (need (im (.hdr .sp)).toNat d.sig) (some mi) := by
    rw [need, ite_eq_right inc]; rfl
  have h := granted (host := host) hm rep live local0 linked word inp cap hx hg
  rw [Step.setMem_restore hm] at h
  apply h.congr
  intro t g r
  rw [accepted word hx inp cap, need, ite_eq_right inc]
  simp only [Step.Reserve, exists_eq_left, after, Step.setMem_restore hm]

/-- Each possible grant or refusal selects a continuation in its own store. -/
theorem growth (hb : b.valid) (hx : f.module.funcs[(selector im).toNat]? = some a)
    (inc : d.sig.inputs < d.sig.outputs) :
    models P host s f ma mi im b ws ready
      (Step.branch (Room.emit (Write.slot d.sig.inputs (d.sig.outputs - 1)).emit)
        (Step.answer .allocation) (invokeWord registered (selector im).toNat d.sig)) := by
  let R := Step.Reserve P ma mi (need (im (.hdr .sp)).toNat d.sig)
  let yes := Step.answer .allocation
  let no := invokeWord registered (selector im).toNat d.sig
  have read := Guard.room (P := P) (host := host) hm rep hb inp cap inc
  have leaf (out) (hg : R out) :
      Matches P host (Conforms P host s f ma mi im b ws ready) (Room.postStore s ma out) f
        (if Room.flag out = 0 then no else yes) (after P host s f ma im a d.sig out) := by
    cases out with
    | none => exact answer .allocation
    | some next => exact granted hm rep live local0 linked word inp cap hx hg
  have leaves (q : Conforms P host s f ma mi im b ws ready) (u : Store H) (v : Cell)
      (choice : ∃ out, R out ∧ u = Room.postStore s ma out ∧ v = Room.flag out) :
      ResultExits P host 1 ⟨u, f, expression (if v = 0 then no else yes)⟩ := by
    obtain ⟨out, hg, rfl, rfl⟩ := choice
    exact (leaf out hg).exits q
  refine ⟨?_, ?_, fun q => Guard.guard_exits read (leaves q)⟩
  · intro t g r effect
    obtain ⟨out, hg, run⟩ := (accepted word hx inp cap).mp effect
    exact guard_steps read ⟨out, hg, rfl, rfl⟩ ((leaf out hg).steps run)
  · intro q t g r run
    obtain ⟨_, _, ⟨out, hg, rfl, rfl⟩, rest⟩ := (Guard.guard_iff read (leaves q)).mp run
    exact (accepted word hx inp cap).mpr ⟨out, hg, (leaf out hg).reflect q rest⟩

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Proofs
