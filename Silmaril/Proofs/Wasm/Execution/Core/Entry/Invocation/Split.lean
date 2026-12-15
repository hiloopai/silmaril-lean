module

public import Silmaril.Wasm.Execution.Core.Entry.Invocation.Defs
public import Silmaril.Wasm.Abstract.HostCall.Defs
public import Silmaril.Wasm.Execution.Core.Entry.Defs
import Silmaril.Wasm.Abstract.HostCall.Thms
import Silmaril.Wasm.Execution.Core.InversionHost.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Exits.Thms
import Silmaril.Wasm.Execution.Core.Sim.Segments
import Silmaril.Wasm.Execution.Core.Typing.Store
import Silmaril.Wasm.Execution.Core.Properties

public section
namespace Silmaril.Proofs.Wasm.Execution.Core.Entry.Invocation

open Silmaril.Wasm Silmaril.Wasm.Execution.Core Silmaril.Wasm.Execution.Core.Entry.Invocation
  Silmaril.Wasm.Numerics Silmaril.Wasm.Validation Silmaril.Wasm.Abstract

variable {H : Type} {P : Profile} {host : HostSemantics H}

theorem pastCall_vals (vs : List Val) (rest : List Admin) :
    PastCall (vals vs ++ rest) ↔ PastCall rest := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simpa only [vals, List.map_cons, List.cons_append, PastCall,
      Admin.val?_toAdmin, Option.isSome_some, ↓reduceIte] using ih

theorem pastCall_result (r : Result) : PastCall r.toAdmin := by
  cases r with
  | values vs => simpa only [List.append_nil, Result.toAdmin] using (pastCall_vals vs []).mpr trivial
  | trap | throw => exact ⟨id, trivial⟩

theorem pastCall_exit {n : Nat} {cont : Expr} {b out : List Admin}
    (h : LabelExit n cont b out) : PastCall b := by
  cases h with
  | vals vs => exact pastCall_result (.values vs)
  | trap => exact pastCall_result .trap
  | throw a => exact pastCall_result (.throw a)
  | brZero | brSucc | ret =>
    simp only [List.append_assoc, List.singleton_append, pastCall_vals]
    exact ⟨id, trivial⟩
  | returnCall hc =>
    simp only [List.append_assoc, List.singleton_append, pastCall_vals]
    obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := Admin.isReturnCallRef_cases hc <;> exact ⟨id, trivial⟩

private theorem ret_call {c : Admin} (hc : c.IsReturnCallRef) (m : ModuleInst) :
    (c.retToCallIn m).IsCallRef := by
  obtain ⟨x, rfl⟩ | ⟨t, rfl⟩ := Admin.isReturnCallRef_cases hc
  · simp only [Admin.retToCallIn]
    split <;> trivial
  · trivial

private theorem split_args {d : DefType} {ps rs ps' rs' : Ty (.list .val)}
    {ws us ws' us' : List Val} (he : Expand d (.func ps rs))
    (he' : Expand d (.func ps' rs')) (hn : us.length = ps.length)
    (hn' : us'.length = ps'.length) (h : ws ++ us = ws' ++ us') : ws = ws' ∧ us = us' := by
  have eq := Expand.func_eq he he'
  cases eq
  exact List.append_inj' h (hn.trans hn'.symm)

/-- Split at the first result, replaying that particular callee run in any
caller frame. The two induction hypotheses cover call entry and an active
frame. Tail calls transfer from the second case back to the first. -/
private theorem split {c dest : Config H} {N : Nat}
    (run : StepsN P host N c dest) (done : PastCall dest.code) :
    (∀ (s : Store H) (f : Frame) (ws us : List Val) (a : Nat) (cr : Admin)
      (rest : List Admin) (fi : FuncInst H) (ps rs : Ty (.list .val)),
      c = ⟨s, f, vals (ws ++ us) ++ .ref (.func a) :: cr :: rest⟩ →
      cr.IsCallRef → s.funcs[a]? = some fi → Expand fi.type (.func ps rs) → us.length = ps.length →
      ∃ (t : Store H) (r : Result) (k : Nat), k < N ∧
        (∀ (g : Frame) (d : Admin), d.IsCallRef →
          Steps P host ⟨s, g, vals us ++ [.ref (.func a), d]⟩ ⟨t, g, r.toAdmin⟩) ∧
        StepsN P host k ⟨t, f, vals ws ++ r.toAdmin ++ rest⟩ dest) ∧
    (∀ (s : Store H) (f : Frame) (ws : List Val) (n : Nat) (F : Frame) (b rest : List Admin),
      c = ⟨s, f, vals ws ++ .frame n F b :: rest⟩ →
      ∃ (t : Store H) (r : Result) (k : Nat), k < N ∧
        (∀ g : Frame, Steps P host ⟨s, g, [.frame n F b]⟩ ⟨t, g, r.toAdmin⟩) ∧
        StepsN P host k ⟨t, f, vals ws ++ r.toAdmin ++ rest⟩ dest) := by
  induction run with
  | refl =>
    constructor
    · intro s f ws us a cr rest fi ps rs eq hc
      rw [eq, pastCall_vals] at done
      change PastCall (cr :: rest) at done
      simp [PastCall, Admin.val?_of_isCallRef hc, hc] at done
    · intro s f ws n F b rest eq
      rw [eq, pastCall_vals] at done
      exact done.2.elim
  | @head N c d dest st tail ih =>
    obtain ⟨calls, frames⟩ := ih done
    constructor
    · intro s f ws us a cr rest fi ps rs eq hc hf he hn
      subst c
      cases code : fi.code with
      | wasm fn =>
        obtain ⟨ws', us', _, _, hs, he', hn', rfl⟩ := st.callRef_wasm_inv_seq hc hf code
        obtain ⟨rfl, rfl⟩ := split_args he he' hn hn' hs
        obtain ⟨t, r, k, hk, replay, cont⟩ := frames s f ws _ _ _ rest rfl
        exact ⟨t, r, k, by omega, fun g _ h => .head (.callRefFunc h hf he' hn' code) (replay g), cont⟩
      | host hh =>
        obtain ⟨ws', us', _, _, hs, he', hn', answer⟩ := st.callRef_host_inv_seq hc hf code
        obtain ⟨rfl, rfl⟩ := split_args he he' hn hn' hs
        rcases answer with ⟨t, r, hr, rfl⟩ | ⟨_, rfl⟩
        · exact ⟨t, r, N, by omega, fun _ _ h => .single (.callRefHost h hf he hn code hr), tail⟩
        · obtain ⟨t, r, k, hk, replay, cont⟩ :=
            calls s f ws us a cr rest fi ps rs (by simp) hc hf he hn
          exact ⟨t, r, k, by omega, replay, cont⟩
    · intro s f ws n F b rest eq
      subst c
      obtain ⟨e, step, rfl⟩ := Step.ctx_in_seq (X := .frame n F b) trivial st
      rcases step.frame_inv with ⟨s', F', b', inner, rfl⟩ | ⟨out, exit, rfl⟩
      · obtain ⟨t, r, k, hk, replay, cont⟩ := frames s' f ws n F' b' rest (by simp)
        exact ⟨t, r, k, by omega, fun g => .head (.ctxtFrame inner) (replay g), cont⟩
      · have lift := fun g => FrameExit.step (P := P) (host := host) (f := g) exit
        cases exit with
        | vals | ret => exact ⟨s, .values _, N, by omega, fun g => .single (lift g), tail⟩
        | trap | returnCallNull => exact ⟨s, .trap, N, by omega, fun g => .single (lift g), tail⟩
        | throw a => exact ⟨s, .throw a, N, by omega, fun g => .single (lift g), tail⟩
        | @returnCallAddr _ us a cr _ fi ps rs hc hf he hn =>
          have hcr := ret_call hc F.module
          obtain ⟨t, r, k, hk, replay, cont⟩ :=
            calls s f ws us a _ rest fi ps rs (by simp) hcr hf he hn
          exact ⟨t, r, k, by omega, fun g => .head (lift g) (replay g _ hcr), cont⟩

variable {s t : Store H} {f : Frame} {a : Nat} {fi : FuncInst H} {x : FuncIdx}
  {ps rs : Ty (.list .val)} {ws args : List Val} {cr : Admin} {rest : List Admin}
  {N : Nat} {dest : Config H} {r : Result}

theorem invoke_eq (hf : s.funcs[a]? = some fi) :
    invoke s a args = ⟨s, {}, vals args ++ [.ref (.func a), .callRefType fi.type]⟩ := by
  simp [invoke, hf]

theorem callRef_stepsN (hc : cr.IsCallRef) (hf : s.funcs[a]? = some fi)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length)
    (done : PastCall dest.code)
    (run : StepsN P host N ⟨s, f, vals (ws ++ args) ++ .ref (.func a) :: cr :: rest⟩ dest) :
    ∃ (t : Store H) (r : Result) (k : Nat), k < N ∧
      Entry.Finishes P host (invoke s a args) ⟨t, {}, r.toAdmin⟩ r ∧
      StepsN P host k ⟨t, f, vals ws ++ r.toAdmin ++ rest⟩ dest := by
  obtain ⟨t, r, k, hk, replay, cont⟩ := (split run done).1 _ _ _ _ _ _ _ _ _ _ rfl hc hf he hn
  rw [invoke_eq hf]
  exact ⟨t, r, k, hk, ⟨replay {} _ trivial, rfl⟩, cont⟩

theorem call_stepsN (hx : f.module.funcs[x.toNat]? = some a) (hf : s.funcs[a]? = some fi)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length)
    (done : PastCall dest.code)
    (run : StepsN P host N ⟨s, f, vals (ws ++ args) ++ .plain (.call x) :: rest⟩ dest) :
    ∃ (t : Store H) (r : Result) (k : Nat), k < N ∧
      Entry.Finishes P host (invoke s a args) ⟨t, {}, r.toAdmin⟩ r ∧
      StepsN P host k ⟨t, f, vals ws ++ r.toAdmin ++ rest⟩ dest := by
  cases run with
  | refl => exact ((pastCall_vals _ _).mp done).2.elim
  | head st tail =>
    obtain ⟨a', fi', hx', hf', rfl⟩ := st.call_vals_inv_seq
    cases Option.some.inj (hx'.symm.trans hx)
    cases Option.some.inj (hf'.symm.trans hf)
    obtain ⟨t, r, k, hk, replay, cont⟩ := callRef_stepsN (cr := .callRefType fi.type) trivial hf he hn done tail
    exact ⟨t, r, k, by omega, replay, cont⟩

theorem from_result (run : Steps P host ⟨s, f, r.toAdmin⟩ dest) :
    dest = ⟨s, f, r.toAdmin⟩ := by
  rcases run.cases_head with eq | ⟨_, step, _⟩
  · exact eq.symm
  · exact (Step.result_stuck r step).elim

theorem invoke_replay (hf : s.funcs[a]? = some fi)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length)
    (run : Entry.Finishes P host (invoke s a args) dest r) :
    dest.frame = {} ∧ ∀ (g : Frame) (d : Admin), d.IsCallRef →
      Steps P host ⟨s, g, vals args ++ [.ref (.func a), d]⟩ ⟨dest.store, g, r.toAdmin⟩ := by
  rw [invoke_eq hf] at run
  obtain ⟨N, counted⟩ := stepsN_of_steps run.1
  have done : PastCall dest.code := run.2 ▸ pastCall_result r
  obtain ⟨t, r', _, _, replay, cont⟩ :=
    (split counted done).1 s {} [] args a _ [] fi ps rs rfl trivial hf he hn
  simp only [vals, List.map_nil, List.nil_append, List.append_nil] at cont
  have hd := from_result (stepsN_steps cont)
  subst dest
  exact ⟨rfl, fun g d h => run.2 ▸ replay g d h⟩

theorem callRef_seq (hc : cr.IsCallRef) (hf : s.funcs[a]? = some fi)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length)
    (run : Entry.Finishes P host (invoke s a args) dest r) :
    Steps P host ⟨s, f, vals (ws ++ args) ++ .ref (.func a) :: cr :: rest⟩
      ⟨dest.store, f, vals ws ++ r.toAdmin ++ rest⟩ := by
  have h := (invoke_replay hf he hn run).2 f cr hc
  simpa using h.ctxtInstrs (vs := ws) (rest := rest)

theorem call_seq (hx : f.module.funcs[x.toNat]? = some a) (hf : s.funcs[a]? = some fi)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length)
    (run : Entry.Finishes P host (invoke s a args) dest r) :
    Steps P host ⟨s, f, vals (ws ++ args) ++ .plain (.call x) :: rest⟩
      ⟨dest.store, f, vals ws ++ r.toAdmin ++ rest⟩ := by
  have resolve : Steps P host ⟨s, f, [.plain (.call x)]⟩
      ⟨s, f, [.ref (.func a), .callRefType fi.type]⟩ := .single (.call hx hf)
  have enter := resolve.ctxtInstrs (vs := ws ++ args) (rest := rest)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at enter
  exact enter.trans (callRef_seq trivial hf he hn run)

theorem callRef_seq_iff (hc : cr.IsCallRef) (hf : s.funcs[a]? = some fi)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length)
    (done : PastCall dest.code) :
    Steps P host ⟨s, f, vals (ws ++ args) ++ .ref (.func a) :: cr :: rest⟩ dest ↔
      ∃ (t : Store H) (r : Result), Entry.Finishes P host (invoke s a args) ⟨t, {}, r.toAdmin⟩ r ∧
        Steps P host ⟨t, f, vals ws ++ r.toAdmin ++ rest⟩ dest := by
  constructor
  · intro run
    obtain ⟨_, count⟩ := stepsN_of_steps run
    obtain ⟨t, r, _, _, hr, hk⟩ := callRef_stepsN hc hf he hn done count
    exact ⟨t, r, hr, stepsN_steps hk⟩
  · rintro ⟨t, r, hr, hk⟩
    exact (callRef_seq hc hf he hn hr).trans hk

theorem call_seq_iff (hx : f.module.funcs[x.toNat]? = some a) (hf : s.funcs[a]? = some fi)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length)
    (done : PastCall dest.code) :
    Steps P host ⟨s, f, vals (ws ++ args) ++ .plain (.call x) :: rest⟩ dest ↔
      ∃ (t : Store H) (r : Result), Entry.Finishes P host (invoke s a args) ⟨t, {}, r.toAdmin⟩ r ∧
        Steps P host ⟨t, f, vals ws ++ r.toAdmin ++ rest⟩ dest := by
  constructor
  · intro run
    obtain ⟨_, count⟩ := stepsN_of_steps run
    obtain ⟨t, r, _, _, hr, hk⟩ := call_stepsN hx hf he hn done count
    exact ⟨t, r, hr, stepsN_steps hk⟩
  · rintro ⟨t, r, hr, hk⟩
    exact (call_seq hx hf he hn hr).trans hk

private theorem isolated {g : Frame} :
    (∃ (u : Store H) (res : Result), Entry.Finishes P host (invoke s a args) ⟨u, {}, res.toAdmin⟩ res ∧
      Steps P host ⟨u, f, vals [] ++ res.toAdmin ++ []⟩ ⟨t, g, r.toAdmin⟩) ↔
    g = f ∧ Entry.Finishes P host (invoke s a args) ⟨t, {}, r.toAdmin⟩ r := by
  simp only [vals, List.map_nil, List.nil_append, List.append_nil]
  constructor
  · rintro ⟨u, res, run, last⟩
    obtain ⟨rfl, rfl, eq⟩ := Config.mk.inj (from_result last)
    exact ⟨rfl, eq ▸ run.1, rfl⟩
  · rintro ⟨rfl, run⟩
    exact ⟨t, r, run, .refl⟩

theorem callRef_iff (hc : cr.IsCallRef) (hf : s.funcs[a]? = some fi)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length) {g : Frame} :
    Steps P host ⟨s, f, vals args ++ [.ref (.func a), cr]⟩ ⟨t, g, r.toAdmin⟩ ↔
      g = f ∧ Entry.Finishes P host (invoke s a args) ⟨t, {}, r.toAdmin⟩ r :=
  (callRef_seq_iff (ws := []) (rest := []) hc hf he hn (pastCall_result r)).trans isolated

theorem call_iff (hx : f.module.funcs[x.toNat]? = some a) (hf : s.funcs[a]? = some fi)
    (he : Expand fi.type (.func ps rs)) (hn : args.length = ps.length) {g : Frame} :
    Steps P host ⟨s, f, vals args ++ [.plain (.call x)]⟩ ⟨t, g, r.toAdmin⟩ ↔
      g = f ∧ Entry.Finishes P host (invoke s a args) ⟨t, {}, r.toAdmin⟩ r :=
  (call_seq_iff (ws := []) (rest := []) hx hf he hn (pastCall_result r)).trans isolated

theorem continuation_iff (end_ : ∀ c, ¬ Step P host dest c) :
    Steps P host ⟨t, f, vals ws ++ r.toAdmin ++ rest⟩ dest ↔
      match r with
      | .values vs => Steps P host ⟨t, f, vals (ws ++ vs) ++ rest⟩ dest
      | .trap => dest = ⟨t, f, [.trap]⟩
      | .throw addr => dest = ⟨t, f, throwing addr⟩ := by
  cases r with
  | values vs => simp [Result.toAdmin]
  | trap =>
    constructor
    · intro run
      simp only [Result.toAdmin, List.append_assoc, List.singleton_append] at run
      exact steps_trap_head run end_
    · rintro rfl
      by_cases h : ws ≠ [] ∨ rest ≠ []
      · exact .single (.trapInstrs h)
      · simp only [not_or, not_not] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .refl
  | throw addr =>
    constructor
    · exact fun run => steps_throw_head run end_
    · rintro rfl
      by_cases h : ws ≠ [] ∨ rest ≠ []
      · exact .single (.throwRefInstrs h)
      · simp only [not_or, not_not] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .refl

end Silmaril.Proofs.Wasm.Execution.Core.Entry.Invocation
