module

public import Silmaril.Formats.Sqlite.JsonPath.Profile.Defs
public import Silmaril.Formats.Json.Ordered

public section

namespace Silmaril.Proofs.Formats.Sqlite.JsonPath.Profile

open Silmaril.Formats Silmaril.Formats.Sqlite.JsonPath
open Silmaril.Formats.Sqlite.JsonPath.Profile

theorem ofProfileStep_toProfileStep (s : Step) :
    ofProfileStep (toProfileStep s) = s := by
  cases s <;> rfl

theorem toProfileStep_ofProfileStep (s : JsonPathProfile.SQLite.Step) :
    toProfileStep (ofProfileStep s) = s := by
  cases s <;> rfl

theorem ofProfilePath_toProfilePath (p : Path) :
    ofProfilePath (toProfilePath p) = p := by
  simp [ofProfilePath, toProfilePath, List.map_map, Function.comp_def,
    ofProfileStep_toProfileStep]

theorem toProfilePath_ofProfilePath (p : JsonPathProfile.SQLite.Path) :
    toProfilePath (ofProfilePath p) = p := by
  simp [ofProfilePath, toProfilePath, List.map_map, Function.comp_def,
    toProfileStep_ofProfileStep]

theorem toProfilePath_ofReadPath (rpath : JsonPathProfile.ReadPath) :
    toProfilePath (ofReadPath rpath) = JsonPathProfile.SQLite.ofReadPath rpath := by
  simp [toProfilePath, ofReadPath, ofReadStep, JsonPathProfile.SQLite.ofReadPath,
    List.map_map, Function.comp_def, toProfileStep_ofProfileStep]

private theorem filter_eq_of_nodup_fst {K V : Type} [BEq K] [LawfulBEq K]
    (target : K) :
    ∀ (entries : List (K × V)),
      (entries.map Prod.fst).Nodup →
      match entries.find? (fun e => e.1 == target) with
      | none => entries.filter (fun e => e.1 == target) = []
      | some found => entries.filter (fun e => e.1 == target) = [found]
  | [], _ => rfl
  | (k, v) :: rest, hnodup => by
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnotmem, hnodup_rest⟩
    by_cases hk : (k == target) = true
    · have hkeq : k = target := beq_iff_eq.mp hk
      subst hkeq
      have hrest_empty : rest.filter (fun e => e.1 == k) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he hmatch
        have heq : e.1 = k := beq_iff_eq.mp hmatch
        exact hnotmem (heq ▸ List.mem_map_of_mem he)
      simp [List.find?, List.filter, hrest_empty]
    · have ih := filter_eq_of_nodup_fst target rest hnodup_rest
      simp only [List.find?, List.filter, hk]
      exact ih

private theorem resolveStep_eq_ok_resolveStepBy_of_wellFormed {N : Type}
    {root : JsonWire.Ast N} (hwf : root.WellFormed) (step : JsonPathProfile.ReadStep) :
    JsonPathProfile.resolveStep root step =
      .ok (resolveStepBy JsonWire.stringUnits root (ofReadStep step)) := by
  cases step with
  | absolute jstep =>
    cases jstep with
    | index i =>
      cases root <;> rfl
    | key name =>
      cases root with
      | scalar _ | list _ => rfl
      | map entries =>
        simp only [JsonPathProfile.resolveStep, JsonWire.Path.resolveStep,
          RawJsonPath.resolveStepBy, resolveStepBy, ofReadStep,
          JsonPathProfile.SQLite.ofReadStep, ofProfileStep]
        have hnodup : (entries.toEntries.map Prod.fst).Nodup := by
          rw [← RawSyn.keys_eq_toEntries_fst]
          exact hwf.1
        have hfilt := filter_eq_of_nodup_fst (JsonWire.stringUnits name) entries.toEntries hnodup
        cases hfind : entries.toEntries.find? (fun e => e.1 == JsonWire.stringUnits name) with
        | none =>
          rw [hfind] at hfilt
          simp [hfilt]
        | some found =>
          rw [hfind] at hfilt
          rcases found with ⟨k, v⟩
          simp [hfilt]
  | fromEnd dist =>
    obtain ⟨_ | k, hpos⟩ := dist
    · exact (Nat.lt_irrefl 0 hpos).elim
    · cases root with
      | scalar _ | map _ => rfl
      | list elems =>
        simp only [JsonPathProfile.resolveStep, resolveStepBy, ofReadStep,
          JsonPathProfile.SQLite.ofReadStep, ofProfileStep]
        split <;> rfl

private theorem wellFormed_of_resolveStepBy {N : Type}
    {root child : JsonWire.Ast N} {step : Step}
    (hwf : root.WellFormed)
    (h : resolveStepBy JsonWire.stringUnits root step = some child) :
    child.WellFormed := by
  cases step with
  | bareLabel name | quotedLabel name =>
    cases root with
    | scalar _ | list _ => cases h
    | map entries =>
      simp only [resolveStepBy] at h
      cases hfind : entries.toEntries.find? (fun e => e.1 == JsonWire.stringUnits name) with
      | none => simp [hfind] at h
      | some found =>
        simp only [hfind, Option.map_some, Option.some.injEq] at h
        subst h
        have hmem := List.mem_of_find?_eq_some hfind
        exact (RawSyn.wellFormed_obj_iff entries).mp hwf.2 found hmem
  | index i =>
    cases root with
    | scalar _ | map _ => cases h
    | list elems =>
      simp only [resolveStepBy] at h
      have hmem := List.mem_of_getElem? h
      exact (RawSyn.wellFormed_arr_iff elems).mp hwf child hmem
  | fromEnd n =>
    cases n with
    | zero => cases h
    | succ k =>
      cases root with
      | scalar _ | map _ => cases h
      | list elems =>
        simp only [resolveStepBy] at h
        split at h
        · have hmem := List.mem_of_getElem? h
          exact (RawSyn.wellFormed_arr_iff elems).mp hwf child hmem
        · cases h
  | append => cases h

theorem resolve_eq_ok_resolveWire_of_wellFormed {N : Type}
    {root : JsonWire.Ast N} (hwf : root.WellFormed) (rpath : JsonPathProfile.ReadPath) :
    JsonPathProfile.resolve root rpath = .ok (resolveWire root (ofReadPath rpath)) := by
  induction rpath generalizing root with
  | nil => rfl
  | cons step rest ih =>
    simp only [JsonPathProfile.resolve, resolveWire, ofReadPath, List.map_cons, resolveBy]
    rw [resolveStep_eq_ok_resolveStepBy_of_wellFormed hwf step]
    cases hstep : resolveStepBy JsonWire.stringUnits root (ofReadStep step) with
    | none => rfl
    | some child =>
      exact ih (wellFormed_of_resolveStepBy hwf hstep)

end Silmaril.Proofs.Formats.Sqlite.JsonPath.Profile
