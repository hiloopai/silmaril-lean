module

public import Silmaril.Wasm.V1.SOS.FamilyInversion.Defs

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.FamilyInversion.Proofs
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution
open Silmaril.Wasm.V1.SOS.NopFamily

 theorem pure_nop {before after : List Admin} (h : PureStep before after)
    (hc : firstRedex before = some (.source .nop)) :
    before = [.source .nop] ∧ after = [] := by
  cases h <;>
    (try simp only [firstRedex_value_cons, firstRedex_append, firstRedex_values,
      Option.none_or] at hc) <;> simp_all [firstRedex, asValue?]

 theorem nop_prefix {H : Type} {host : HostSemantics H} {c d : Config H}
    (h : Step host c d) {tail : List Admin} (hc : c.code = .source .nop :: tail) :
    d = ⟨c.store, c.frame, tail⟩ := by
  induction h generalizing tail with
  | pure s f hp =>
    obtain ⟨hb, ha⟩ := pure_nop hp (by
      simpa [firstRedex, asValue?] using congrArg firstRedex hc)
    simp_all
  | context h vs tl ih =>
    have hn := h.firstRedex_ne_none
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hn
    have hxa : x = .source .nop := by
      have hr := congrArg firstRedex hc
      simpa [hx, firstRedex, asValue?] using hr
    subst x
    obtain ⟨rest, tail₁, hb⟩ := firstRedex_eq_some hx
    dsimp only at hb
    have he : values (vs ++ rest) ++ .source .nop :: (tail₁ ++ tl) =
        values [] ++ .source .nop :: tail := by
      change values vs ++ _ ++ tl = _ at hc
      rw [hb] at hc
      simpa [values, List.map_append, List.append_assoc] using hc
    obtain ⟨hv, _, ht⟩ := values_cons_inj rfl rfl he
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hv
    simp only [values, List.map_nil, List.nil_append] at hb
    have hd := ih hb
    simp_all [values]
  | _ =>
    have hr := congrArg firstRedex hc
    simp only [firstRedex_append, firstRedex_values, Option.none_or,
      firstRedex_value_cons] at hr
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

 theorem pure_label_prefix {n : Nat} {cont : Expr} {tail after : List Admin}
    (h : PureStep [.label n cont (.source .nop :: tail)] after) : False := by
  generalize he : ([.label n cont (.source .nop :: tail)] : List Admin) = before at h
  cases h <;> simp_all [values, value]
  all_goals obtain ⟨_, _, he⟩ := he
  all_goals have hx := congrArg firstRedex he
  all_goals simp only [map_values, firstRedex_append, firstRedex_values, Option.none_or] at hx
  all_goals simp [firstRedex, asValue?] at hx

 theorem framed_body {H : Type} {host : HostSemantics H} {s : Store H} {outer inner : Frame}
    {n l : Nat} {cont : Expr} {tail : List Admin} {d : Config H}
    (h : Step host ⟨s, outer, [.frame n inner [.label l cont (.source .nop :: tail)]]⟩ d) :
    d = ⟨s, outer, [.frame n inner [.label l cont tail]]⟩ := by
  obtain ⟨hf, hi | ⟨after, hp, _, _⟩⟩ := h.frame_inv (p := []) (q := []) rfl
  · obtain ⟨fr, code, hi, hc⟩ := hi
    rcases hi.label_inv (p := []) (q := []) rfl with ⟨body, hb, hcode⟩ | ⟨after, hp, _, _, _⟩
    · have he := nop_prefix hb rfl
      cases d
      simp_all [values]
    · exact (pure_label_prefix hp).elim
  · exact (pure_frame_label hp).elim

 theorem body_empty {H : Type} {host : HostSemantics H} {s : Store H} {outer inner : Frame}
    {n l : Nat} {cont : Expr} {d : Config H}
    (h : Step host ⟨s, outer, [.frame n inner [.label l cont []]]⟩ d) :
    d = ⟨s, outer, [.frame n inner []]⟩ := by
  obtain ⟨hf, hi | ⟨after, hp, _, _⟩⟩ := h.frame_inv (p := []) (q := []) rfl
  · obtain ⟨fr, code, hi, hc⟩ := hi
    have he := StartInversion.label_empty_successor hi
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
    | zero => exact ⟨.frame, rfl, body_empty h⟩
    | succ k =>
      have hc : config s n (.body (k + 1)) =
          ⟨(prepared s n).store, outer s,
            [.frame 0 (outer s) [.label 0 [] (.source .nop :: expression (List.replicate k .nop))]]⟩ := by
        simp [config, expression, List.replicate_succ]
      rw [hc] at h
      exact ⟨.body k, rfl, framed_body h⟩
  | frame =>
    have he := (EmptyFrame.step_iff_native host (c := config s n .frame) rfl).mpr h
    exact ⟨.done, rfl, by simpa [EmptyFrame.step, config] using he.symm⟩
  | done => exact (h.firstRedex_ne_none rfl).elim

 theorem rank_step {n : Nat} {p q : Phase} (h : advance n p = some q) :
    rank n p = rank n q + 1 := by
  cases p with
  | body k => cases k <;> cases h <;> rfl
  | invoke | frame => cases h; rfl
  | done => cases h

 theorem config_injective {H : Type} (s : Store H) (n : Nat) :
    Function.Injective (config s n) := by
  intro p q he
  cases p <;> cases q <;> simp_all [config, NoStart.initial, prepared, expression]

 theorem step_iff {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat)
    (p : Phase) (d : Config H) : Step host (config s n p) d ↔
      ∃ q, advance n p = some q ∧ d = config s n q := by
  constructor
  · exact successor
  · rintro ⟨q, hq, rfl⟩
    exact advance_step host s n hq

 theorem no_stutter {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) (p : Phase) :
    ¬ Step host (config s n p) (config s n p) := by
  intro h
  obtain ⟨q, hq, he⟩ := successor h
  have hp := config_injective s n he
  subst q
  have hr := rank_step hq
  omega

 theorem terminal_iff {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) (p : Phase) :
    Terminal host (config s n p) ↔ p = .done := by
  constructor
  · intro ht
    cases p with
    | invoke => exact (ht _ (advance_step host s n (p := .invoke) rfl)).elim
    | body k =>
      cases k with
      | zero => exact (ht _ (advance_step host s n (p := .body 0) rfl)).elim
      | succ k => exact (ht _ (advance_step host s n (p := .body (k+1)) rfl)).elim
    | frame => exact (ht _ (advance_step host s n (p := .frame) rfl)).elim
    | done => rfl
  · rintro rfl d h
    exact h.firstRedex_ne_none rfl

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
    (ht : Terminal host d) : k = n + 3 ∧ d = config s n .done := by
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
    after = (prepared s n).store ∧ f = outer s ∧ r = .values [] := by
  obtain ⟨q, hd⟩ := reachable h
  have hc := congrArg (fun c : Config H => firstRedex c.code) hd
  cases q <;> cases r <;> simp [config, NoStart.initial, prepared, result] at hc
  have he := congrArg Config.code hd
  have hs := congrArg Config.store hd
  have hf := congrArg Config.frame hd
  simp [config, result, values] at he
  subst he
  exact ⟨hs, hf, rfl⟩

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

 theorem instantiation_iff {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat)
    (after : Store H) (module : ModuleInst) (r : Result) :
    Instantiation host s (sourceModule n) [] after module r ↔
      after = (prepared s n).store ∧ module = (prepared s n).module ∧ r = .values [] := by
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
end Silmaril.Wasm.V1.SOS.FamilyInversion.Proofs
