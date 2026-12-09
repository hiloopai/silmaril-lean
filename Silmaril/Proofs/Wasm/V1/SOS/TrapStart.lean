module

public import Silmaril.Wasm.V1.SOS.TrapStart.Defs

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.TrapStart.Proofs
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution
open Silmaril.Wasm.V1.Validation
open NopFamily (StepsN)

 theorem typed (n : Nat) (C : Context) :
    ExprType C (List.replicate n .nop ++ [.unreachable]) [] [] := by
  induction n with
  | zero => exact .singleton (.unreachable [] [])
  | succ n ih => exact .cons .nop ih

 theorem valid (n : Nat) : ModuleValid (sourceModule n) where
  types := by simp [sourceModule, FuncTypeValid]
  imports := by simp [sourceModule]
  functions := by
    intro f hf
    simp only [sourceModule, List.mem_singleton] at hf
    subst f
    exact ⟨⟨[], []⟩, rfl, by simp [FuncTypeValid], typed n _⟩
  tables := by simp [sourceModule]
  memories := by simp [sourceModule]
  globals := by simp [sourceModule]
  elements := by simp [sourceModule]
  data := by simp [sourceModule]
  start := by simp [sourceModule, StartValid, moduleContext, function, importedGlobals, Idx.toNat]
  exports := by simp [sourceModule]
  uniqueExports := by simp [sourceModule]
  singleTable := by simp [moduleContext, sourceModule]
  singleMemory := by simp [moduleContext, sourceModule]

 theorem prepare_exact {H : Type} (s : Store H) (n : Nat) :
    prepare? s (sourceModule n) [] = some (prepared s n) := by
  simp [prepare?, allocate?, sourceModule, function, importedInstance, addresses,
    prepared, instanceFor, Idx.toNat]

 theorem advance_step {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat)
    {p q : Phase} (h : advance n p = some q) : Step host (config s n p) (config s n q) := by
  cases p with
  | invoke =>
    cases h
    have hf : (prepared s n).store.funcs[s.funcs.length]? =
        some (.wasm ⟨[], []⟩ (instanceFor s) (function n)) := by simp [prepared]
    simpa [config, NoStart.initial, outer, prepared, instanceFor, function, values] using
      (Step.invokeWasm (host := host) (prepared s n).store (outer s) ⟨s.funcs.length⟩
        ⟨[], []⟩ (instanceFor s) (function n) [] hf rfl (by decide))
  | body k =>
    cases k with
    | zero => cases h; exact .frame (.label (.pure _ _ .unreachable) 0 []) 0 (outer s)
    | succ k =>
      cases h
      have hx : expression (List.replicate (k+1) .nop ++ [.unreachable]) =
          .source .nop :: expression (List.replicate k .nop ++ [.unreachable]) := by
        rw [List.replicate_succ]; rfl
      simp only [config]
      rw [hx]
      exact .frame (.label (by simpa only [values, List.map_nil, List.nil_append,
        List.singleton_append] using
        (Step.context (Step.pure (host := host) (prepared s n).store (outer s) .nop) []
          (expression (List.replicate k .nop ++ [.unreachable])))) 0 []) 0 (outer s)
  | labelTrap => cases h; exact .frame (.pure _ _ (.labelTrap 0 [])) 0 (outer s)
  | frameTrap => cases h; exact .pure _ _ (.frameTrap 0 (outer s))
  | done => cases h

 theorem body_trace {H : Type} (host : HostSemantics H) (s : Store H) (n k : Nat) :
    StepsN host (k + 3) (config s n (.body k)) (config s n .done) := by
  induction k with
  | zero =>
    exact .cons (advance_step host s n (p := .body 0) rfl)
      (.cons (advance_step host s n (p := .labelTrap) rfl)
        (.cons (advance_step host s n (p := .frameTrap) rfl) (.refl _)))
  | succ k ih => exact .cons (advance_step host s n (p := .body (k+1)) rfl) ih

 theorem trace {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) :
    StepsN host (n + 4) (NoStart.initial (prepared s n)) (config s n .done) :=
  .cons (advance_step host s n (p := .invoke) rfl) (body_trace host s n n)

 theorem instantiated {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) :
    Instantiation host s (sourceModule n) [] (prepared s n).store (prepared s n).module .trap := by
  refine ⟨valid n, ?_, prepared s n, prepare_exact s n, rfl, ?_⟩
  · simp [ImportsMatch, sourceModule]
  · exact (trace host s n).erase

 theorem context_singleton {H : Type} {host : HostSemantics H}
    {s s' : Store H} {f f' : Frame} {before after : List Admin}
    (h : Step host ⟨s, f, before⟩ ⟨s', f', after⟩)
    {vs : List Value} {tail : List Admin} {x : Admin}
    (he : values vs ++ before ++ tail = [x]) : vs = [] ∧ before = [x] ∧ tail = [] := by
  rcases List.append_eq_singleton_iff.mp he with ⟨hb, _⟩ | ⟨hb, ht⟩
  · obtain ⟨_, hb⟩ := List.append_eq_nil_iff.mp hb
    have hn := h.firstRedex_ne_none
    simp_all
  · rcases List.append_eq_singleton_iff.mp hb with ⟨hv, hb⟩ | ⟨_, hb⟩
    · have hv' : vs = [] := by simpa [values] using hv
      exact ⟨hv', hb, ht⟩
    · have hn := h.firstRedex_ne_none
      simp_all

 theorem unreachable {H : Type} {host : HostSemantics H} {c d : Config H}
    (h : Step host c d) (hc : c.code = [.source .unreachable]) :
    d = ⟨c.store, c.frame, [.trap]⟩ := by
  induction h with
  | pure s f hp => cases hp <;> simp_all [values, value]
  | context h vs tail ih =>
    obtain ⟨rfl, hb, rfl⟩ := context_singleton h hc
    simpa [values] using ih hb
  | _ =>
    have hr := congrArg firstRedex hc
    simp only [firstRedex_append, firstRedex_values, Option.none_or, firstRedex_value_cons] at hr
    simp [firstRedex_cons, asValue?] at hr

 theorem map_values (vs : List Value) : List.map value vs = values vs := rfl

 theorem pure_frame_label {n l : Nat} {f : Frame} {cont : Expr} {body after : List Admin}
    (h : PureStep [.frame n f [.label l cont body]] after) : False := by
  generalize he : ([.frame n f [.label l cont body]] : List Admin) = before at h
  cases h <;> simp_all [values, value]
  all_goals obtain ⟨_, _, he⟩ := he
  all_goals have hx := congrArg firstRedex he
  all_goals simp only [map_values, firstRedex_append, firstRedex_values, Option.none_or] at hx
  all_goals simp [firstRedex, asValue?] at hx

 theorem pure_label_unreachable {n : Nat} {cont : Expr} {after : List Admin}
    (h : PureStep [.label n cont [.source .unreachable]] after) : False := by
  generalize he : ([.label n cont [.source .unreachable]] : List Admin) = before at h
  cases h <;> simp_all [values, value]
  all_goals obtain ⟨_, _, he⟩ := he
  all_goals have hx := congrArg firstRedex he
  all_goals simp only [map_values, firstRedex_append, firstRedex_values, Option.none_or] at hx
  all_goals simp [firstRedex, asValue?] at hx

 theorem pure_label_trap {n : Nat} {cont : Expr} {after : List Admin}
    (h : PureStep [.label n cont [.trap]] after) : after = [.trap] := by
  generalize he : ([.label n cont [.trap]] : List Admin) = before at h
  cases h <;> simp_all [values, value]
  all_goals obtain ⟨_, _, he⟩ := he
  all_goals have hx := congrArg firstRedex he
  all_goals simp only [map_values, firstRedex_append, firstRedex_values, Option.none_or] at hx
  all_goals simp [firstRedex, asValue?] at hx

 theorem framed_unreachable {H : Type} {host : HostSemantics H} {s : Store H}
    {outer inner : Frame} {d : Config H}
    (h : Step host ⟨s, outer, [.frame 0 inner [.label 0 [] [.source .unreachable]]]⟩ d) :
    d = ⟨s, outer, [.frame 0 inner [.label 0 [] [.trap]]]⟩ := by
  obtain ⟨hf, hi | ⟨after, hp, _, _⟩⟩ := h.frame_inv (p := []) (q := []) rfl
  · obtain ⟨fr, code, hi, hc⟩ := hi
    rcases hi.label_inv (p := []) (q := []) rfl with ⟨body, hb, hcode⟩ | ⟨after, hp, _, _, _⟩
    · have he := unreachable hb rfl
      cases d
      simp_all [values]
    · exact (pure_label_unreachable hp).elim
  · exact (pure_frame_label hp).elim

 theorem framed_label_trap {H : Type} {host : HostSemantics H} {s : Store H}
    {outer inner : Frame} {d : Config H}
    (h : Step host ⟨s, outer, [.frame 0 inner [.label 0 [] [.trap]]]⟩ d) :
    d = ⟨s, outer, [.frame 0 inner [.trap]]⟩ := by
  obtain ⟨hf, hi | ⟨after, hp, _, _⟩⟩ := h.frame_inv (p := []) (q := []) rfl
  · obtain ⟨fr, code, hi, hc⟩ := hi
    rcases hi.label_inv (p := []) (q := []) rfl with ⟨body, hb, _⟩ | ⟨after, hp, hs, hfr, hcode⟩
    · exact (FrameTrap.trap_no_step hb).elim
    · have he := pure_label_trap hp
      cases d
      simp_all [values]
  · exact (pure_frame_label hp).elim

 theorem successor {H : Type} {host : HostSemantics H} {s : Store H} {n : Nat}
    {p : Phase} {d : Config H} (h : Step host (config s n p) d) :
    ∃ q, advance n p = some q ∧ d = config s n q := by
  cases p with
  | invoke =>
    have hf : (prepared s n).store.funcs[s.funcs.length]? =
        some (.wasm ⟨[], []⟩ (instanceFor s) (function n)) := by simp [prepared]
    have he := StartInversion.invoke_successor h rfl hf
    refine ⟨.body n, rfl, ?_⟩
    simpa [config, NoStart.initial, outer, prepared, function] using he
  | body k =>
    cases k with
    | zero => exact ⟨.labelTrap, rfl, framed_unreachable h⟩
    | succ k =>
      have hc : config s n (.body (k + 1)) =
          ⟨(prepared s n).store, outer s,
            [.frame 0 (outer s) [.label 0 [] (.source .nop ::
              expression (List.replicate k .nop ++ [.unreachable]))]]⟩ := by
        simp [config, expression, List.replicate_succ, List.map_append]
      rw [hc] at h
      exact ⟨.body k, rfl, FamilyInversion.framed_nop_prefix h⟩
  | labelTrap => exact ⟨.frameTrap, rfl, framed_label_trap h⟩
  | frameTrap =>
    have he := (FrameTrap.step_iff_native host (c := config s n .frameTrap) rfl).mpr h
    exact ⟨.done, rfl, by simpa [FrameTrap.step, config] using he.symm⟩
  | done => exact (FrameTrap.trap_no_step h).elim

 theorem step_iff {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat)
    (p : Phase) (d : Config H) : Step host (config s n p) d ↔
      ∃ q, advance n p = some q ∧ d = config s n q := by
  constructor
  · exact successor
  · rintro ⟨q, hq, rfl⟩; exact advance_step host s n hq

 theorem rank_step {n : Nat} {p q : Phase} (h : advance n p = some q) :
    rank n p = rank n q + 1 := by
  cases p with
  | body k => cases k <;> cases h <;> rfl
  | invoke | labelTrap | frameTrap => cases h; rfl
  | done => cases h

 theorem terminal_iff {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) (p : Phase) :
    FamilyInversion.Terminal host (config s n p) ↔ p = .done := by
  constructor
  · intro ht
    cases p with
    | invoke => exact (ht _ (advance_step host s n (p := .invoke) rfl)).elim
    | body k =>
      cases k with
      | zero => exact (ht _ (advance_step host s n (p := .body 0) rfl)).elim
      | succ k => exact (ht _ (advance_step host s n (p := .body (k+1)) rfl)).elim
    | labelTrap => exact (ht _ (advance_step host s n (p := .labelTrap) rfl)).elim
    | frameTrap => exact (ht _ (advance_step host s n (p := .frameTrap) rfl)).elim
    | done => rfl
  · rintro rfl d h
    exact FrameTrap.trap_no_step h

 theorem counted {H : Type} {host : HostSemantics H} {s : Store H} {n k : Nat}
    {a b : Config H} (h : StepsN host k a b) (p : Phase) (ha : a = config s n p) :
    ∃ q, b = config s n q ∧ k + rank n q = rank n p := by
  induction h generalizing p with
  | refl => exact ⟨p, ha, by omega⟩
  | cons hs _ ih =>
    rw [ha] at hs
    obtain ⟨q, hq, hd⟩ := successor hs
    obtain ⟨r, hr, hk⟩ := ih q hd
    have hd := rank_step hq
    exact ⟨r, hr, by omega⟩

 theorem maximal_length {H : Type} {host : HostSemantics H} {s : Store H} {n k : Nat}
    {d : Config H} (h : StepsN host k (NoStart.initial (prepared s n)) d)
    (ht : FamilyInversion.Terminal host d) : k = n + 4 ∧ d = config s n .done := by
  obtain ⟨q, hd, hk⟩ := counted h .invoke rfl
  rw [hd] at ht
  have hq := (terminal_iff host s n q).mp ht
  subst q
  exact ⟨by simpa [rank] using hk, hd⟩

 theorem reachable {H : Type} {host : HostSemantics H} {s : Store H} {n : Nat}
    {d : Config H} (h : Steps host (NoStart.initial (prepared s n)) d) :
    ∃ q, d = config s n q := by
  induction h with
  | refl => exact ⟨.invoke, rfl⟩
  | tail _ hs ih =>
    obtain ⟨p, rfl⟩ := ih
    obtain ⟨q, _, hd⟩ := successor hs
    exact ⟨q, hd⟩

 theorem terminal_result {H : Type} {host : HostSemantics H} {s after : Store H}
    {n : Nat} {f : Frame} {r : Result}
    (h : Steps host (NoStart.initial (prepared s n)) ⟨after, f, result r⟩) :
    after = (prepared s n).store ∧ f = outer s ∧ r = .trap := by
  obtain ⟨q, hd⟩ := reachable h
  have hc := congrArg (fun c : Config H => firstRedex c.code) hd
  cases q <;> cases r <;> simp [config, NoStart.initial, prepared, result] at hc
  exact ⟨congrArg Config.store hd, congrArg Config.frame hd, rfl⟩

 theorem no_divergence {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat)
    (p : Phase) : ¬ Diverges host (config s n p) := by
  have aux : ∀ k p, rank n p = k → ¬ Diverges host (config s n p) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro p hp hd
      obtain ⟨d, hs, hd⟩ := hd.unfold
      obtain ⟨q, hq, he⟩ := successor hs
      rw [he] at hd
      have hr := rank_step hq
      exact ih (rank n q) (by omega) q rfl hd
  exact aux (rank n p) p rfl

 theorem no_stutter {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) (p : Phase) :
    ¬ Step host (config s n p) (config s n p) := by
  intro hs
  exact no_divergence host s n p ⟨fun _ => config s n p, rfl, fun _ => hs⟩

 theorem instantiation_iff {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat)
    (after : Store H) (module : ModuleInst) (r : Result) :
    Instantiation host s (sourceModule n) [] after module r ↔
      after = (prepared s n).store ∧ module = (prepared s n).module ∧ r = .trap := by
  constructor
  · intro h
    obtain ⟨p, hp, hm, ht⟩ := h.prepared
    rw [prepare_exact s n] at hp
    cases hp
    subst module
    have hr := terminal_result ht
    exact ⟨hr.1, rfl, hr.2.2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact instantiated host s n

 theorem run_sound {H : Type} (host : HostSemantics H) (s : Store H) (n fuel : Nat)
    (p : Phase) : Steps host (config s n p) (config s n (run n fuel p).1) := by
  induction fuel generalizing p with
  | zero => exact .refl
  | succ fuel ih =>
    simp only [run]
    cases h : advance n p with
    | none => exact .refl
    | some q => exact (advance_step host s n h).steps.trans (ih q)

 theorem body_limit (n k : Nat) : run n (k + 3) (.body k) = (.done, .fuelLimit) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

 theorem run_limit (n : Nat) : run n (n + 4) .invoke = (.done, .fuelLimit) := body_limit n n

 theorem body_trap (n k extra : Nat) :
    run n (k + 4 + extra) (.body k) = (.done, .trapped) := by
  induction k with
  | zero =>
    have he : 0 + 4 + extra = (((extra + 1) + 1) + 1) + 1 := by omega
    rw [he]; rfl
  | succ k ih =>
    have he : k + 1 + 4 + extra = (k + 4 + extra) + 1 := by omega
    rw [he, run, advance]; exact ih

 theorem run_trap (n extra : Nat) : run n (n + 5 + extra) .invoke = (.done, .trapped) := by
  have he : n + 5 + extra = (n + 4 + extra) + 1 := by omega
  rw [he, run, advance]
  exact body_trap n n extra
end Silmaril.Wasm.V1.SOS.TrapStart.Proofs
