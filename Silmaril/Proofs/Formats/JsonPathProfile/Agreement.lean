module

public import Silmaril.Formats.JsonPathProfile.Defs

public section

namespace Silmaril.Proofs.Formats.JsonPathProfile

open Silmaril.Formats Silmaril.Formats.JsonPathProfile

theorem resolve_ofAbsolute {N : Type} (root : JsonWire.Ast N) (path : JsonPath) :
    resolve root (ReadPath.ofAbsolute path) = JsonWire.Path.resolve root path := by
  induction path generalizing root with
  | nil => rfl
  | cons step rest ih =>
    simp only [ReadPath.ofAbsolute, List.map_cons, resolve, resolveStep,
      JsonWire.Path.resolve, JsonWire.Path.resolveStep, RawJsonPath.resolveBy]
    cases RawJsonPath.resolveStepBy JsonWire.stringUnits JsonWire.Path.LookupError.duplicateKey
        root step with
    | error err => rfl
    | ok result =>
      cases result with
      | none => rfl
      | some child => simpa only [ReadPath.ofAbsolute, JsonWire.Path.resolve] using ih child

theorem fromEnd_eq_ok_some_iff {N : Type} (items : JsonWire.Syn N .arr)
    (distance : EndDistance) (target : JsonWire.Ast N) :
    resolveStep (.list items) (.fromEnd distance) = .ok (some target) ↔
      ∃ i : Nat, i + distance.val = items.toList.length ∧ items.toList[i]? = some target := by
  simp only [resolveStep]
  split
  · rename_i h
    change Except.ok items.toList[items.toList.length - distance.val]? = .ok (some target) ↔ _
    simp only [Except.ok.injEq]
    constructor
    · exact fun found => ⟨_, Nat.sub_add_cancel h, found⟩
    · rintro ⟨i, hi, found⟩
      have hi' : items.toList.length - distance.val = i := by omega
      simpa only [hi'] using found
  · rename_i h
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨i, hi, _⟩
      exact (h (by omega)).elim

private theorem rfc_lower_ofReadStep {step : ReadStep} (h : step.IsShared) :
    Rfc9535.lowerSegment (Rfc9535.ofReadStep step) = .ok step := by
  cases step with
  | absolute step =>
    cases step with
    | key _ => rfl
    | index i =>
      have bound : i ≤ Rfc9535.maxIndex := h
      simp [Rfc9535.ofReadStep, Rfc9535.lowerSegment, Rfc9535.lowerIndex, bound]
  | fromEnd distance =>
    obtain ⟨_ | n, positive⟩ := distance
    · exact (Nat.lt_irrefl 0 positive).elim
    · have bound : n + 1 ≤ Rfc9535.maxIndex := h
      simp [Rfc9535.ofReadStep, Rfc9535.lowerSegment, Rfc9535.lowerIndex, bound]

private theorem sqlite_lower_ofReadStep {step : ReadStep} (h : step.IsShared) :
    SQLite.lowerStep (SQLite.ofReadStep step) = .ok step := by
  cases step with
  | absolute step =>
    cases step with
    | key name =>
      have nonnul : name.contains '\x00' = false := h
      simp [SQLite.ofReadStep, SQLite.lowerStep, SQLite.lowerLabel, nonnul]
    | index _ => rfl
  | fromEnd distance =>
    obtain ⟨_ | n, positive⟩ := distance
    · exact (Nat.lt_irrefl 0 positive).elim
    · rfl

private theorem mapM_map_eq_ok {Syntax Error : Type} (encode : ReadStep → Syntax)
    (lower : Syntax → Except Error ReadStep) {path : ReadPath}
    (h : ∀ step ∈ path, lower (encode step) = .ok step) :
    (path.map encode).mapM lower = .ok path := by
  induction path with
  | nil => rfl
  | cons step rest ih =>
    have first := h step (List.mem_cons_self ..)
    have tail := ih (fun s mem => h s (List.mem_cons_of_mem _ mem))
    simp [List.mapM_cons, first, tail]
    rfl

theorem rfc_lower_ofReadPath {path : ReadPath} (h : path.IsShared) :
    Rfc9535.lower (Rfc9535.ofReadPath path) = .ok path :=
  mapM_map_eq_ok _ _ (fun step mem => rfc_lower_ofReadStep (h step mem))

theorem sqlite_lower_ofReadPath {path : ReadPath} (h : path.IsShared) :
    SQLite.lowerRead (SQLite.ofReadPath path) = .ok path :=
  mapM_map_eq_ok _ _ (fun step mem => sqlite_lower_ofReadStep (h step mem))

end Silmaril.Proofs.Formats.JsonPathProfile
