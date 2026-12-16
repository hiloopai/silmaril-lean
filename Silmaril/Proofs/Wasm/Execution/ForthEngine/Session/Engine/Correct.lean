module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Machine
public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Startup
public import Silmaril.Wasm.Execution.ForthEngine.Session.Adequacy
import Silmaril.Wasm.Execution.ForthEngine.Register.State.Thms
import Silmaril.Wasm.Execution.ForthEngine.Single.Thms

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Proofs

open Core Numerics SingleThreaded SingleThreaded.Det
variable {H W : Type} {P : Profile} {host : HostSemantics H} {e : Single.Engine}
  {view : Store H → W} {inv : Store H → Prop} {provider : Machine.Provider W Nat}
  {x y : Single.State W} {s t : Store H}

theorem abi (h : Rep e view inv x s) :
    Interface e.instance_ e.words.length e.base e.bodies e.registered s :=
  ⟨h.basic.resident, h.names, h.init⟩

theorem install (registration : Registration e view inv)
    (h : Rep e view inv x s) (reg : e.registered = true) :
    Rep e view inv x.install (Register.installed s e.instance_ e.words.length) := by
  have link := h.basic.linked
  have table := link.table reg
  have bind := h.init
  rw [reg] at bind
  have call : named (profile neverFail) noHost e.instance_ s .initialize
      (Register.installed s e.instance_ e.words.length) (.done (ForthEngine.Run.status 0)) :=
    (Engine.init_iff bind (fun _ => ⟨_, table⟩)).mpr ⟨rfl, rfl⟩
  have kept := (abi h).after (.inl rfl) call
  obtain ⟨ok, same⟩ := registration reg h.basic.invariant
  refine ⟨⟨kept.resident, ?_, h.basic.mem, h.basic.memory, same.trans h.basic.world, ok⟩,
    kept.names, kept.init⟩
  exact ⟨link.size, link.installed, fun _ => rfl, fun _ => table.install, link.types⟩

private theorem returned (hh : host = noHost ∨ HostOk host) (h : Rep e view inv x s)
    {op : Step.Basic} {r : Result} (out : invoked P host e.base s op t r)
    (post : Single.Rep e view inv y t) : Rep e view inv y t := by
  have call : named P host e.instance_ s (.basic op) t (.done r) :=
    (basic_iff h.basic.resident.installed).mpr ⟨r, out, rfl⟩
  exact ⟨post, h.names, ((abi h).after hh call).init⟩

theorem machine_exact (hh : host = noHost ∨ HostOk host)
    (hb : e.bounds.valid) (contract : Single.Contract P host e view inv provider)
    (registration : Registration e view inv) :
    Exact (machine P e provider) (named P host e.instance_) (Rep e view inv) := by
  have atom := Single.exact_basic hh hb contract
  refine engine_exact hh (loops e.bounds e.words e.registered) abi
    (fun h reg => ⟨_, h.basic.linked.table reg⟩) (install registration) ?_
  constructor
  · intro x s op y r h b
    obtain ⟨t, run, post⟩ := atom.forward h.basic b
    exact ⟨t, run, returned hh h run post⟩
  · intro x s op t r h run
    obtain ⟨y, b, post⟩ := atom.backward h.basic run
    exact ⟨y, b, returned hh h run post⟩

theorem requests_exact
    (h : Exact (machine P e provider) (named P host e.instance_) (Rep e view inv)) :
    Exact (client (machine P e provider)) (Call P host e.instance_) (Rep e view inv) := by
  have raw (names : Names e.instance_) := client_exact names
    (fun {_ _} (rep : Rep e view inv _ _) => ⟨rep.basic.resident.installed, rep.init⟩) h
  exact ⟨fun rep => (raw rep.names).forward rep, fun rep => (raw rep.names).backward rep⟩

theorem encoded_runs
    (h : Exact (machine P e provider) (named P host e.instance_) (Rep e view inv)) :
    Exact (Session.Run (machine P e provider))
      (fun s cs => Session.Run (Call P host e.instance_) s (cs.map Cmd.encode)) (Rep e view inv) := by
  constructor
  · intro _ _ _ _ _ hr run
    obtain ⟨t, trace, post⟩ := h.runs.forward hr run
    exact ⟨t, (Session.Run.map_iff Cmd.encode).mp trace, post⟩
  · intro _ _ _ _ _ hr trace
    exact h.runs.backward hr ((Session.Run.map_iff Cmd.encode).mpr trace)

theorem checked {o : GrowOracle}
    (h : Exact (client (machine (profile o) e provider)) (Call (profile o) noHost e.instance_) (Rep e view inv)) :
    Exact (Session.Run (client (machine (profile o) e provider)))
      (fun s qs t rs => ∃ fuel, run? o fuel e.instance_ s qs = some (t, rs)) (Rep e view inv) := by
  constructor
  · intro _ _ _ _ _ hr run
    obtain ⟨t, trace, post⟩ := h.runs.forward hr run
    exact ⟨t, (Session.run_iff hr.basic.resident.valid).mp trace, post⟩
  · intro _ _ _ _ _ hr trace
    exact h.runs.backward hr ((Session.run_iff hr.basic.resident.valid).mpr trace)

end Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Proofs
