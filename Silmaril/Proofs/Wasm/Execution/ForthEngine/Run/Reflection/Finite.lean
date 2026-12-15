module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Reflection.Iteration
public import Silmaril.Wasm.Execution.ForthEngine.Run.Reduction.Thms

/-! # Equivalence with completed invocations, without a safety or termination premise -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Proofs

open Core Numerics Validation Entry.Invocation

variable {H : Type} {P : Profile} {host : HostSemantics H}
  {mi : ModuleInst} {idx : FuncIdx} {addr : Nat} {ready : Store H → Prop}
  {s t : Store H} {r : Result} {b : Option Nat} {k : Nat} {x : BitVec 32}

theorem callIff (ok : StepOK P host mi idx addr ready) (hs : ready s) :
    StepCall P host mi idx s t r ↔ Invoked P host addr s t r := by
  obtain ⟨_, hf, he⟩ := ok.bound s hs
  constructor
  · intro hc
    let frame := Frame.forCall mi [] [i32]
    exact ((call_iff (f := frame) (args := []) ok.index hf he rfl).mp (hc frame rfl)).2
  · intro hr f hm
    exact (call_iff (args := []) (hm ▸ ok.index) hf he rfl).mpr ⟨rfl, hr⟩

theorem replayCalls (ok : StepOK P host mi idx addr ready) (hs : ready s)
    (h : Executes (Invoked P host addr) b k s t r) :
    Executes (StepCall P host mi idx) b k s t r := by
  induction h with
  | pause => exact .pause
  | stop h hr => exact .stop ((callIff ok hs).mpr h) hr
  | more h _ ih => exact .more ((callIff ok hs).mpr h) (ih (readyNext ok hs h))

theorem runExits (ok : StepOK P host mi idx addr ready) (hs : ready s) :
    ResultExits P host 1 (runStart mi idx s x) := by
  intro c out run hx
  obtain ⟨_, r, _, hr⟩ := loopFinite (b := x) (runTrip ok) hs run hx
  exact ⟨r, hr⟩

theorem driveExits (ok : StepOK P host mi idx addr ready) (hs : ready s) :
    ResultExits P host 1 (driveStart mi idx s) := by
  intro c out run hx
  obtain ⟨_, r, _, hr⟩ := loopFinite (b := ()) (driveTrip ok) hs run hx
  exact ⟨r, hr⟩

theorem runIff (ok : StepOK P host mi idx addr ready) (hs : ready s) :
    (∃ g, Steps P host (runStart mi idx s x) ⟨t, g, r.toAdmin⟩) ↔
      ∃ k, Executes (Invoked P host addr) (some x.toNat) k s t r := by
  constructor
  · rintro ⟨g, path⟩
    obtain ⟨k, u, h, eq⟩ := loopFinite (b := x) (runTrip ok) hs path (LabelExit.result (n := 1) r)
    cases resultInj eq
    exact ⟨k, h⟩
  · rintro ⟨_, h⟩
    exact run_steps (replayCalls ok hs h)

theorem driveIff (ok : StepOK P host mi idx addr ready) (hs : ready s) :
    (∃ g, Steps P host (driveStart mi idx s) ⟨t, g, r.toAdmin⟩) ↔
      ∃ k, Executes (Invoked P host addr) none k s t r := by
  constructor
  · rintro ⟨g, path⟩
    obtain ⟨k, u, h, eq⟩ := loopFinite (b := ()) (driveTrip ok) hs path (LabelExit.result (n := 1) r)
    cases resultInj eq
    exact ⟨k, h⟩
  · rintro ⟨_, h⟩
    exact drive_steps (replayCalls ok hs h)

private theorem arity (h : Executes (Invoked P host addr) b k s t r) :
    ∀ vs, r = .values vs → vs.length = 1 := by
  rintro vs rfl
  rcases h.shape with done | he
  · cases done; rfl
  · cases he; rfl

variable {a : Nat} {fi : FuncInst H} {fn : Func} {ty : TypeIdx} {ps : Ty (.list .val)} {args : List Val}

private theorem installed {final : Config H} (lookup : s.funcs[a]? = some fi) (code : fi.code = .wasm fn)
    (sig : Expand fi.type (.func ps (.cons .i32 .nil))) (argc : args.length = ps.length)
    (exits : ResultExits P host 1 ⟨s, Frame.forCall fi.module args fn.locals, expression fn.body⟩)
    (body : (∃ g, Steps P host ⟨s, Frame.forCall fi.module args fn.locals, expression fn.body⟩
      ⟨final.store, g, r.toAdmin⟩) ↔ ∃ k, Executes (Invoked P host addr) b k s final.store r) :
    Entry.Finishes P host (invoke s a args) final r ↔
      final.frame = {} ∧ final.code = r.toAdmin ∧
        ∃ k, Executes (Invoked P host addr) b k s final.store r := by
  rw [invoke_result_iff lookup code sig argc exits]
  constructor
  · exact fun h => ⟨h.1, h.2.1, body.mp h.2.2.2⟩
  · rintro ⟨frame, result, k, h⟩
    exact ⟨frame, result, arity h, body.mpr ⟨k, h⟩⟩

theorem runFinishesIff {final : Config H} (ok : StepOK P host fi.module idx addr ready) (hs : ready s)
    (lookup : s.funcs[a]? = some fi) (code : fi.code = .wasm (runFunc ty idx))
    (sig : Expand fi.type (.func (.cons .i32 .nil) (.cons .i32 .nil))) :
    Entry.Finishes P host (invoke s a [.i32 x]) final r ↔
      final.frame = {} ∧ final.code = r.toAdmin ∧
        ∃ k, Executes (Invoked P host addr) (some x.toNat) k s final.store r :=
  installed lookup code sig rfl (runExits ok hs) (runIff ok hs)

theorem driveFinishesIff {final : Config H} (ok : StepOK P host fi.module idx addr ready) (hs : ready s)
    (lookup : s.funcs[a]? = some fi) (code : fi.code = .wasm (driveFunc ty idx))
    (sig : Expand fi.type (.func .nil (.cons .i32 .nil))) :
    Entry.Finishes P host (invoke s a []) final r ↔
      final.frame = {} ∧ final.code = r.toAdmin ∧
        ∃ k, Executes (Invoked P host addr) none k s final.store r :=
  installed lookup code sig rfl (driveExits ok hs) (driveIff ok hs)

end Silmaril.Wasm.Execution.ForthEngine.Run.Proofs
