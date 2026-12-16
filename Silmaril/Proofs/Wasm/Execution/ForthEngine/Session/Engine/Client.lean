module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Client
public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Thms
import Silmaril.Wasm.Execution.ForthEngine.Register.Entry.Thms
import Silmaril.Wasm.Execution.ForthEngine.Session.Adequacy
import Silmaril.Wasm.Execution.ForthEngine.Module.Thms

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Proofs

open Core Numerics Validation SingleThreaded.Det
variable {S H : Type} {mi : ModuleInst} {P : Profile} {host : HostSemantics H}
  {n base : Nat} {reg : Bool} {bodies : Module.Bodies} {s t : Store H} {r : Reply}
  {f : Transition S Cmd Reply} {repr : S → Store H → Prop}

theorem init_iff (bind : Initializer mi n base reg s)
    (table : reg = true → ∃ ready, Register.Rep s mi n ready) :
    named P host mi s .initialize t r ↔
      command (invoked P host base) (installer mi n reg) s .initialize t r := by
  cases reg with
  | false => exact Engine.absent_iff (q := Cmd.initialize.encode) bind
  | true =>
    obtain ⟨_, ready⟩ := table rfl
    exact Register.initialize_call_iff ready bind.2 Module.Export.reset.expand bind.1

private theorem nullary {vs : List Val} (h : List.Forall₂ (ValOk s) vs []) : vs = [] :=
  by cases h; rfl

private theorem unary {vs : List Val} (h : List.Forall₂ (ValOk s) vs [.i32]) :
    ∃ x, vs = [.i32 x] := by
  cases h with
  | cons hv rest =>
    obtain ⟨x, rfl⟩ := hv.i32_invRT'
    exact ⟨x, by rw [nullary rest]⟩

private theorem binary {vs : List Val} (h : List.Forall₂ (ValOk s) vs [.i32, .i32]) :
    ∃ x y, vs = [.i32 x, .i32 y] := by
  cases h with
  | cons hv rest =>
    obtain ⟨x, rfl⟩ := hv.i32_invRT'
    obtain ⟨y, rfl⟩ := unary rest
    exact ⟨x, y, rfl⟩

private theorem export_encoded (e : Module.Export) {vs : List Val}
    (ok : List.Forall₂ (ValOk s) vs (e.params.map liftVal)) :
    ∃ c : Cmd, (⟨e.name, vs⟩ : Request) = c.encode := by
  cases e with
  | reset => cases nullary ok; exact ⟨.basic .reset, rfl⟩
  | append => obtain ⟨x, y, rfl⟩ := binary ok; exact ⟨.basic (.append (x, y)), rfl⟩
  | push => obtain ⟨x, rfl⟩ := unary ok; exact ⟨.basic (.push x), rfl⟩
  | enter => obtain ⟨x, rfl⟩ := unary ok; exact ⟨.basic (.enter x), rfl⟩
  | peek => obtain ⟨x, rfl⟩ := unary ok; exact ⟨.basic (.peek x), rfl⟩
  | depth => cases nullary ok; exact ⟨.basic .depth, rfl⟩
  | pc => cases nullary ok; exact ⟨.basic .pc, rfl⟩
  | step => cases nullary ok; exact ⟨.basic .step, rfl⟩
  | run => obtain ⟨x, rfl⟩ := unary ok; exact ⟨.run x, rfl⟩
  | drive => cases nullary ok; exact ⟨.drive, rfl⟩

theorem covered (hi : Module.Installed s mi n base bodies) (names : Names mi)
    (bind : Initializer mi n base reg s) {q : Request} {a : Nat} (ok : Admitted mi s q a) :
    ∃ c : Cmd, q = c.encode := by
  rcases q with ⟨name, vs⟩
  obtain ⟨lookup, typed⟩ := ok
  rcases names name a lookup with rfl | ⟨e, rfl⟩
  · cases reg with
    | false => cases bind.symm.trans lookup
    | true =>
      cases Option.some.inj (bind.1.symm.trans lookup)
      obtain ⟨fi, ps, rs, hf, he, hv⟩ := typed
      cases Option.some.inj (bind.2.symm.trans hf)
      cases Expand.det Module.Export.reset.expand he
      cases nullary hv
      exact ⟨.initialize, rfl⟩
  · cases Option.some.inj ((hi.lookup e).symm.trans lookup)
    exact export_encoded e ((hi.invokeOk_iff e).mp typed)

theorem client_exact (names : Names mi)
    (bind : ∀ {x s}, repr x s → Module.Installed s mi n base bodies ∧ Initializer mi n base reg s)
    (h : Exact f (named P host mi) repr) :
    Exact (client f) (Call P host mi) repr := by
  have bad {x s q} (rep : repr x s) (outside : ¬ ∃ c : Cmd, q = c.encode) :
      ¬ ∃ a, Admitted mi s q a := by
    rintro ⟨_, ok⟩
    exact outside (covered (bind rep).1 names (bind rep).2 ok)
  constructor
  · intro x s q y r inv step
    rcases step with ⟨c, rfl, step⟩ | ⟨outside, rfl, rfl⟩
    · exact h.forward inv step
    · exact ⟨s, .reject (bad inv outside), inv⟩
  · intro x s q t r inv call
    by_cases encoded : ∃ c : Cmd, q = c.encode
    · obtain ⟨c, rfl⟩ := encoded
      obtain ⟨y, step, post⟩ := h.backward (q := c) inv call
      exact ⟨y, .inl ⟨c, rfl, step⟩, post⟩
    · cases call with
      | reject _ => exact ⟨x, .inr ⟨encoded, rfl, rfl⟩, inv⟩
      | invoke ok _ => exact (bad inv encoded ⟨_, ok⟩).elim

theorem interface_after {q : Request} (hh : host = noHost ∨ HostOk host)
    (hs : Interface mi n base bodies reg s) (h : Call P host mi s q t r) :
    Interface mi n base bodies reg t := by
  refine ⟨hs.resident.after hh h, hs.names, ?_⟩
  cases reg with
  | false => exact hs.init
  | true =>
    have ext : Extend s t := by
      rcases hh with rfl | hh
      · exact (h.preserves_noHost hs.resident.valid).2
      · exact (h.preserves hh hs.resident.valid).2
    obtain ⟨⟨d, m, code⟩, at_, hd, hm, hc, _⟩ := ext.funcs.get hs.init.2
    have eq := hc _ rfl
    cases hd
    cases hm
    cases eq
    exact ⟨hs.init.1, at_⟩

theorem admits_iff (hs : Interface mi n base bodies reg s) (q : Request) :
    (∃ a, Admitted mi s q a) ↔ ∃ c : Cmd, q = c.encode ∧ (c = .initialize → reg = true) := by
  have hi := hs.resident.installed
  constructor
  · rintro ⟨a, h⟩
    obtain ⟨c, rfl⟩ := covered hi hs.names hs.init h
    refine ⟨c, rfl, ?_⟩
    rintro rfl
    cases reg with
    | true => rfl
    | false => cases hs.init.symm.trans h.1
  · rintro ⟨c, rfl, enabled⟩
    cases c with
    | basic op => exact ⟨_, Engine.basic_admitted hi op⟩
    | run fuel => exact ⟨_, hi.lookup .run, hi.invokeOk .run (.cons (.num _) .nil)⟩
    | drive => exact ⟨_, hi.lookup .drive, hi.invokeOk .drive .nil⟩
    | «initialize» =>
      cases enabled rfl
      exact ⟨_, hs.init.1, _, _, _, hs.init.2, Module.Export.reset.expand, .nil⟩

theorem repeated_init_iff (bind : Initializer mi n base true s) {ready : Bool}
    (table : Register.Rep s mi n ready) (k : Nat) {rs : List Reply} :
    Session.Run (Call P host mi) s (List.replicate (k + 1) Cmd.initialize.encode) t rs ↔
      t = Register.installed s mi n ∧ rs = List.replicate (k + 1) (.done (ForthEngine.Run.status 0)) := by
  have one := fun {s t : Store H} {r : Reply} {b : Bool} (h : Initializer mi n base true s)
      (ht : Register.Rep s mi n b) =>
    show Call P host mi s Cmd.initialize.encode t r ↔
      t = Register.installed s mi n ∧ r = .done (ForthEngine.Run.status 0) from
      init_iff h (fun _ => ⟨_, ht⟩)
  induction k generalizing s ready rs with
  | zero =>
    constructor
    · intro h
      cases h with
      | cons first tail =>
        cases tail
        obtain ⟨rfl, rfl⟩ := (one bind table).mp first
        exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact .cons ((one bind table).mpr ⟨rfl, rfl⟩) (.nil _)
  | succ k ih =>
    have rest := fun {rs : List Reply} => ih
      (show Initializer mi n base true (Register.installed s mi n) from bind) table.install (rs := rs)
    constructor
    · intro h
      rw [List.replicate_succ] at h
      cases h with
      | cons first tail =>
        obtain ⟨rfl, rfl⟩ := (one bind table).mp first
        obtain ⟨eq, rfl⟩ := rest.mp tail
        exact ⟨eq.trans table.idempotent, List.replicate_succ.symm⟩
    · rintro ⟨eq, rfl⟩
      rw [List.replicate_succ (n := k + 1), List.replicate_succ (n := k + 1)]
      exact .cons ((one bind table).mpr ⟨rfl, rfl⟩)
        (rest.mpr ⟨eq.trans table.idempotent.symm, rfl⟩)

theorem malformed_iff (hs : Interface mi n base bodies reg s) {q : Request}
    (bad : ¬ ∃ c : Cmd, q = c.encode) :
    Call P host mi s q t r ↔ t = s ∧ r = .rejected := by
  have no : ¬ ∃ a, Admitted mi s q a := fun ⟨_, h⟩ =>
    bad (covered hs.resident.installed hs.names hs.init h)
  constructor
  · intro h
    cases h with
    | reject _ => exact ⟨rfl, rfl⟩
    | invoke ok _ => exact (no ⟨_, ok⟩).elim
  · rintro ⟨rfl, rfl⟩
    exact .reject no

theorem engine_exact {basic : Transition S Step.Basic Result} {enable : S → S}
    (hh : host = noHost ∨ HostOk host) (code : Loops n bodies)
    (abi : ∀ {x s}, repr x s → Interface mi n base bodies reg s)
    (table : ∀ {x s}, repr x s → reg = true → ∃ ready, Register.Rep s mi n ready)
    (post : ∀ {x s}, repr x s → reg = true → repr (enable x) (Register.installed s mi n))
    (atom : Exact basic (invoked P host base) repr) :
    Exact (command basic (if reg then some enable else none)) (named P host mi) repr := by
  refine Engine.lift_exact (install := installer mi n reg) hh code (fun h => (abi h).resident)
    atom ?_ (fun h => init_iff (abi h).init (table h))
  cases reg with
  | false => exact .none
  | true => exact .some (fun _ _ h => post h rfl)

end Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Proofs
