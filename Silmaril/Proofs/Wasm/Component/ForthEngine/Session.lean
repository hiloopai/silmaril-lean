module

public import Silmaril.Wasm.Component.ForthEngine.Session.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Session.Exec
import Silmaril.Wasm.Component.ForthEngine.Binary.Thms
import Silmaril.Wasm.Component.ForthEngine.Interface.Thms
import Silmaril.Wasm.Component.Reference.DirectLift.Session.Thms
import Silmaril.Wasm.Execution.ForthEngine.Session.Adequacy

/-! # Repeated calls to the instantiated engine, in both directions -/

public section
namespace Silmaril.Wasm.ForthEngineComponent.Proofs

open Component Component.Reference Component.Reference.DirectLift Component.Runtime
open Execution.Core Numerics SingleThreaded Game

variable {ws : Execution.ForthEngine.Words.Table} {registered : Bool} {m : Wasm.Module} {args : Root.Args}
  {P : Profile} {prof : ProfileKind} {cfg final : Machine.Config (core3P P) Unit}
  {k : Nat} {s t : Store Nat} {out : CallOutcome} {i : Input registered}

private theorem invokeOk {I : ScalarInstance} (ok : I.WellFormed s) (q : I.F.Op) :
    InvokeOk s (I.addr q.1) q.2.val := by
  obtain ⟨fi, atAddr, typed⟩ := ok.export_type q.1
  refine ⟨fi, _, _, atAddr, typed, ?_⟩
  rw [Validation.Ty.toList_ofList, List.forall₂_map_right_iff]
  exact q.2.property.flip.imp fun v ty h => (ScalarType.hasVal_iff_valOk s ty v).mp h

private abbrev ready (d : Link ws registered m args) (k : Nat)
    (cfg : Machine.Config (core3P P) Unit) :=
  Ready (scalar registered d.addr d.store) (methodFuncs registered d.addr) k cfg

private theorem admitted (d : Link ws registered m args) (h : ready d k cfg)
    (q : Session.Query (scalar registered d.addr d.store))
    (ha : (scalar registered d.addr d.store).addr q.question.1 = d.addr i.method)
    (hv : q.question.2.val = i.request.args) :
    Execution.ForthEngine.Session.Admitted d.inst (Session.storeOf cfg) i.request (d.addr i.method) := by
  refine ⟨d.exported _ i.enabled, ?_⟩
  rw [← ha, ← hv]
  obtain ⟨_, _, _, rfl, wf, _⟩ := h
  exact invokeOk wf q.question

private theorem core_iff (d : Link ws registered m args) (h : ready d k cfg)
    (q : Session.Query (scalar registered d.addr d.store)) (he : q.export_ = i.method.export_)
    (ha : (scalar registered d.addr d.store).addr q.question.1 = d.addr i.method)
    (hv : q.question.2.val = i.request.args) :
    Session.coreCall P (scalar registered d.addr d.store) (Session.storeOf cfg) k q t out ↔
      ∃ r, coreStep P d.inst (Session.storeOf cfg) i t (.done r) ∧ Reports i.method.export_ out r := by
  have ok := admitted d h q ha hv
  unfold Session.coreCall
  rw [he, ha, hv]
  constructor
  · rintro ⟨_, r, run, rep, rfl⟩
    exact ⟨r, .invoke ok run, rep⟩
  · rintro ⟨r, call, rep⟩
    obtain ⟨f, _, run, same, eq⟩ := (Execution.ForthEngine.Session.Call.admitted_iff ok).mp call
    cases eq
    exact ⟨f, r, run, rep, same⟩

private theorem call_iff (d : Link ws registered m args) (h : ready d k cfg) :
    (∃ f, Session.namedCall P prof (methodExports registered) cfg k i.named f out ∧
      t = Session.storeOf f) ↔
    ∃ r, coreStep P d.inst (Session.storeOf cfg) i t (.done r) ∧ Reports i.method.export_ out r := by
  obtain ⟨q, bound, he, name, ha, hv⟩ := query_exists (P := P) (s := d.store) (addr := d.addr) i
  rw [← name]
  exact (Session.call_iff h bound).trans (core_iff d h q he ha hv)

private theorem next (d : Link ws registered m args) (h : ready d k cfg)
    (ran : Session.namedCall P prof (methodExports registered) cfg k i.named final out)
    (returned : out ≠ .trap) : ready d (k + 1) final := by
  obtain ⟨_, bound, _, name, _⟩ := query_exists (P := P) (s := d.store) (addr := d.addr) i
  rw [← name] at ran
  exact Session.ready_after h bound ran returned

variable {xs : List (Input registered)} {rs : List Execution.ForthEngine.Session.Reply}
  {outs : List CallOutcome}

private theorem sendRun (d : Link ws registered m args) (h : ready d k cfg)
    (run : Execution.ForthEngine.Session.Run (coreStep P d.inst) (Session.storeOf cfg) xs t rs)
    (obs : Observations xs rs outs) :
    ∃ f, Session.Run (Session.namedCall P prof (methodExports registered))
      cfg k (xs.map Input.named) f outs ∧ t = Session.storeOf f := by
  induction obs generalizing cfg k with
  | nil => cases run; exact ⟨_, .nil _ _, rfl⟩
  | ret report _ ih =>
    cases run with
    | cons head tail =>
      obtain ⟨mid, call, rfl⟩ := (call_iff (prof := prof) d h).mpr ⟨_, head, report⟩
      obtain ⟨_, steps, same⟩ := ih (next d h call (by simp)) tail
      exact ⟨_, .ret call steps, same⟩
  | trap report =>
    cases run with
    | cons head tail =>
      cases tail
      obtain ⟨_, call, same⟩ := (call_iff (prof := prof) d h).mpr ⟨_, head, report⟩
      exact ⟨_, .trap call, same⟩

private theorem readRun (d : Link ws registered m args) (h : ready d k cfg)
    (ran : Session.Run (Session.namedCall P prof (methodExports registered))
      cfg k (xs.map Input.named) final outs) :
    ∃ rs, Execution.ForthEngine.Session.Run (coreStep P d.inst) (Session.storeOf cfg)
      xs (Session.storeOf final) rs ∧ Observations xs rs outs := by
  generalize eq : xs.map Input.named = names at ran
  induction ran generalizing xs with
  | nil =>
    cases List.map_eq_nil_iff.mp eq
    exact ⟨[], .nil _, .nil⟩
  | ret call _ ih =>
    cases xs with
    | nil => cases eq
    | cons i xs =>
      obtain ⟨rfl, tail⟩ := List.cons.inj eq
      obtain ⟨r, step, report⟩ := (call_iff d h).mp ⟨_, call, rfl⟩
      obtain ⟨_, rest, obs⟩ := ih (next d h call (by simp)) tail
      exact ⟨_, .cons step rest, .ret report obs⟩
  | trap call =>
    cases xs with
    | nil => cases eq
    | cons i xs =>
      obtain ⟨rfl, tail⟩ := List.cons.inj eq
      cases List.map_eq_nil_iff.mp tail
      obtain ⟨r, step, report⟩ := (call_iff d h).mp ⟨_, call, rfl⟩
      exact ⟨_, .cons step (.nil _), .trap report⟩

theorem executes_iff {core bytes : ByteArray} (hw : wrap ws registered core = .ok bytes)
    (hm : Wasm.Binary.Core.decode? core = some m) (d : Link ws registered m args) :
    Executes P prof bytes args xs t outs ↔
      ∃ rs, Execution.ForthEngine.Session.Run (coreStep P d.inst) d.store xs t rs ∧
        Observations xs rs outs := by
  have decode := wrap_decodes hw hm
  obtain ⟨st, prepared, shared, exports, funcs⟩ :=
    prepare_surface d.supplied d.resolved d.installed d.exported
  have typed := Root.prepare?_typed prepared
  rw [shared] at typed
  have wf := scalar_ok typed.1 typed.2 d.typed
  have h : ready d 0 (st.ready P) := by
    unfold Root.State.ready
    rw [shared, funcs]
    refine ⟨_, _, _, rfl, wf, .inl rfl, ?_⟩
    constructor <;> intro _ mem <;> cases mem
  have same : Session.storeOf (st.ready P) = d.store := by
    unfold Root.State.ready
    rw [shared]
    rfl
  constructor
  · rintro ⟨c, cfg, owner, names, final, decoded, init, ran, rfl⟩
    cases Except.ok.inj (decode.symm.trans decoded)
    obtain ⟨rfl, rfl, rfl⟩ := (Root.instantiates_iff prepared).mp init
    rw [exports] at ran
    rw [← same]
    exact readRun d h ran
  · rintro ⟨rs, run, obs⟩
    rw [← same] at run
    obtain ⟨f, ran, eq⟩ := sendRun (prof := prof) d h run obs
    exact ⟨_, _, _, _, f, decode, (Root.instantiates_iff prepared).mpr ⟨rfl, rfl, exports.symm⟩,
      ran, eq⟩

theorem transfer {core bytes : ByteArray} (hw : wrap ws registered core = .ok bytes)
    (hm : Wasm.Binary.Core.decode? core = some m) (d : Link ws registered m args)
    {S : Type} {step : Execution.ForthEngine.Session.Transition S (Input registered)
      Execution.ForthEngine.Session.Reply} {R : S → Store Nat → Prop}
    (compares : Execution.ForthEngine.Session.Exact step (coreStep P d.inst) R)
    {u : S} (start : R u d.store) {A : S → Prop} {B : Store Nat → Prop}
    (agrees : ∀ {v t}, R v t → (A v ↔ B t)) :
    (∃ t, Executes P prof bytes args xs t outs ∧ B t) ↔
      ∃ v rs, Execution.ForthEngine.Session.Run step u xs v rs ∧ Observations xs rs outs ∧ A v := by
  constructor
  · rintro ⟨t, ran, bt⟩
    obtain ⟨rs, run, obs⟩ := (executes_iff hw hm d).mp ran
    obtain ⟨v, vs, av⟩ := (compares.runs.observes_iff start agrees).mpr ⟨t, run, bt⟩
    exact ⟨v, rs, vs, obs, av⟩
  · rintro ⟨v, rs, vs, obs, av⟩
    obtain ⟨t, run, bt⟩ := (compares.runs.observes_iff start agrees).mp ⟨v, vs, av⟩
    exact ⟨t, (executes_iff hw hm d).mpr ⟨rs, run, obs⟩, bt⟩

theorem store_ok (d : Link ws registered m args) : StoreOk d.store := by
  obtain ⟨_, prepared, shared, _⟩ := prepare_surface d.supplied d.resolved d.installed d.exported
  rw [Link.store, ← shared]
  exact (Root.prepare?_typed prepared).1

private theorem map_requests {mi : ModuleInst} :
    Execution.ForthEngine.Session.Run (coreStep P mi) s xs t rs ↔
      Execution.ForthEngine.Session.Run (Execution.ForthEngine.Session.Call P Det.noHost mi)
        s (xs.map Input.request) t rs := by
  induction xs generalizing s rs with
  | nil => constructor <;> intro h <;> cases h <;> exact .nil _
  | cons i xs ih =>
    constructor
    · intro h; cases h with | cons head tail => exact .cons head (ih.mp tail)
    · intro h; cases h with | cons head tail => exact .cons head (ih.mpr tail)

theorem executes_iff_run? {o : GrowOracle} {core bytes : ByteArray}
    (hw : wrap ws registered core = .ok bytes) (hm : Wasm.Binary.Core.decode? core = some m)
    (d : Link ws registered m args) :
    Executes (profile o) prof bytes args xs t outs ↔
      ∃ rs fuel, Execution.ForthEngine.Session.run? o fuel d.inst d.store (xs.map Input.request) =
        some (t, rs) ∧ Observations xs rs outs := by
  rw [executes_iff hw hm d]
  simp only [map_requests, Execution.ForthEngine.Session.run_iff (store_ok d), exists_and_right]

end Silmaril.Wasm.ForthEngineComponent.Proofs
