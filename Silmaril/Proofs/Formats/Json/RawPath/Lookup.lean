module

public import Silmaril.Formats.Json.RawPath.Defs
public import Silmaril.Formats.Json.Ordered

public section

namespace Silmaril.Proofs.Formats.Json.RawPath

open Silmaril.Formats
open Silmaril.Formats.RawJsonPath

universe u v w x

variable {Key : Type v} {Scalar : Type u} [BEq Key]
  {root target : KeyedRawJson Key Scalar} {steps : KeyedJsonPath Key}

private theorem resolve_cons (root : KeyedRawJson Key Scalar) (step : KeyedJsonStep Key)
    (rest : KeyedJsonPath Key) :
    resolve root (step :: rest) =
      match resolveStep root step with
      | .ok (some child) => resolve child rest
      | .ok none => .ok none
      | .error e => .error e := by
  simp only [resolve, resolveBy, resolveStep]
  cases resolveStepBy id LookupError.duplicateKey root step with
  | error e => rfl
  | ok result => cases result <;> rfl

theorem resolveStepBy_eq_ok_some_iff {Name : Type w} {Error : Type x}
    (encodeKey : Name → Key) (duplicateKey : Name → Error) {step : KeyedJsonStep Name} :
    resolveStepBy encodeKey duplicateKey root step = .ok (some target) ↔
      StepReaches root (mapStep encodeKey step) target := by
  cases step with
  | index i =>
    change _ ↔ StepReaches root (.index i) target
    constructor
    · intro hit
      cases root with
      | scalar value => simp [resolveStepBy] at hit
      | list items => exact .index (Except.ok.inj hit)
      | map entries => simp [resolveStepBy] at hit
    · intro reaches
      cases reaches with
      | index hit => simp [resolveStepBy, hit]
  | key name =>
    change _ ↔ StepReaches root (.key (encodeKey name)) target
    constructor
    · intro hit
      cases root with
      | scalar value => simp [resolveStepBy] at hit
      | list items => simp [resolveStepBy] at hit
      | map entries =>
        cases filtered : entries.toEntries.filter (fun e => e.1 == encodeKey name) with
        | nil => simp [resolveStepBy, filtered] at hit
        | cons entry tail =>
          cases tail with
          | nil =>
            obtain ⟨matched, child⟩ := entry
            have hc : child = target := by simpa [resolveStepBy, filtered] using hit
            exact .key (hc ▸ filtered)
          | cons next rest => simp [resolveStepBy, filtered] at hit
    · intro reaches
      cases reaches with
      | key hit => simp [resolveStepBy, hit]

private theorem resolveStep_eq_ok_some_iff {step : KeyedJsonStep Key} :
    resolveStep root step = .ok (some target) ↔ StepReaches root step target := by
  cases step <;> exact resolveStepBy_eq_ok_some_iff id LookupError.duplicateKey

theorem resolve_eq_ok_some_iff :
    resolve root steps = .ok (some target) ↔ Reaches root steps target := by
  induction steps generalizing root with
  | nil =>
    constructor
    · intro hit
      have hr : root = target := Option.some.inj (Except.ok.inj hit)
      cases hr
      exact .nil _
    · intro reach
      cases reach
      rfl
  | cons step rest ih =>
    constructor
    · intro hit
      rw [resolve_cons] at hit
      cases edge : resolveStep root step with
      | error e => simp [edge] at hit
      | ok result =>
        cases result with
        | none => simp [edge] at hit
        | some child =>
          exact .cons (resolveStep_eq_ok_some_iff.mp edge) (ih.mp (by simpa [edge] using hit))
    · intro reach
      cases reach with
      | cons edge tail => simpa [resolve_cons, resolveStep_eq_ok_some_iff.mpr edge] using ih.mpr tail

theorem get?_eq_some_iff : get? root steps = some target ↔ Reaches root steps target := by
  rw [← resolve_eq_ok_some_iff]
  cases hit : resolve root steps <;> simp [get?, hit]

private theorem filter_eq_find?_toList [LawfulBEq Key] (key : Key)
    {entries : List (Key × Scalar)} (h : (entries.map Prod.fst).Nodup) :
    entries.filter (fun e => e.1 == key) = (entries.find? (fun e => e.1 == key)).toList := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨name, value⟩ := entry
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases he : name == key
    · have hk : name = key := beq_iff_eq.mp he
      subst key
      have hn : rest.filter (fun e => e.1 == name) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro entry hm
        simpa using fun (eq : entry.1 = name) => h.1 (eq ▸ List.mem_map_of_mem hm)
      simp [hn]
    · simp [he, ih h.2]

theorem resolve_eq_ok_get?_of_wellFormed {K : Type} [BEq K] [LawfulBEq K]
    {root : KeyedRawJson K Scalar} (h : root.WellFormed) (steps : KeyedJsonPath K) :
    resolve root steps = .ok (root.get? steps) := by
  induction steps generalizing root with
  | nil => rfl
  | cons step rest ih =>
    cases root with
    | scalar value => cases step <;> rfl
    | list items =>
      cases step with
      | key key => rfl
      | index i =>
        cases hit : items.toList[i]? with
        | none => simp [resolve_cons, resolveStep, resolveStepBy, RawSyn.get?, hit]
        | some child =>
          have hc := (RawSyn.wellFormed_arr_iff items).mp h child (List.mem_of_getElem? hit)
          simpa [resolve_cons, resolveStep, resolveStepBy, RawSyn.get?, hit] using ih hc
    | map entries =>
      cases step with
      | index i => rfl
      | key key =>
        obtain ⟨unique, children⟩ := (RawSyn.wellFormed_map_iff entries).mp h
        rw [RawSyn.keys_eq_toEntries_fst] at unique
        have filtered := filter_eq_find?_toList key unique
        cases hit : entries.toEntries.find? (fun e => e.1 == key) with
        | none => simp [resolve_cons, resolveStep, resolveStepBy, RawSyn.get?, filtered, hit]
        | some entry =>
          have hc :=
            (RawSyn.wellFormed_obj_iff entries).mp children entry (List.mem_of_find?_eq_some hit)
          simpa [resolve_cons, resolveStep, resolveStepBy, RawSyn.get?, filtered, hit] using ih hc

end Silmaril.Proofs.Formats.Json.RawPath
