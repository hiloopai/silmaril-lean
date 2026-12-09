module

public import Silmaril.Formats.JsonWire.Path.Defs

import Silmaril.Formats.Json.RawPath.Thms

public section

namespace Silmaril.Proofs.Formats.JsonWire.Path

open Silmaril.Formats
open Silmaril.Formats.JsonWire
open Silmaril.Formats.JsonWire.Path

variable {N : Type} {root target : Ast N} {steps : Steps}

private theorem resolve_cons (root : Ast N) (step : Step) (rest : Steps) :
    resolve root (step :: rest) =
      match resolveStep root step with
      | .ok (some child) => resolve child rest
      | .ok none => .ok none
      | .error e => .error e := by
  simp only [resolve, RawJsonPath.resolveBy, resolveStep]
  cases RawJsonPath.resolveStepBy stringUnits LookupError.duplicateKey root step with
  | error e => rfl
  | ok result => cases result <;> rfl

private theorem resolveStep_eq_ok_some_iff {step : Step} :
    resolveStep root step = .ok (some target) ↔ StepReaches root step target := by
  rw [resolveStep, RawJsonPath.resolveStepBy_eq_ok_some_iff]
  cases step with
  | index i =>
    change RawJsonPath.StepReaches root (.index i) target ↔ StepReaches root (.index i) target
    constructor <;> intro hit <;> cases hit with
    | index hi => exact .index hi
  | key name =>
    change RawJsonPath.StepReaches root (.key (stringUnits name)) target ↔
      StepReaches root (.key name) target
    constructor <;> intro hit <;> cases hit with
    | key hk => exact .key hk

theorem resolve_eq_ok_some_iff :
    resolve root steps = .ok (some target) ↔ Reaches root steps target := by
  induction steps generalizing root with
  | nil =>
    constructor
    · intro h
      have hr : root = target := Option.some.inj (Except.ok.inj h)
      cases hr
      exact .nil _
    · intro h
      cases h
      rfl
  | cons step rest ih =>
    constructor
    · intro h
      cases he : resolveStep root step with
      | error e => simp [resolve_cons, he] at h
      | ok result =>
        cases result with
        | none => simp [resolve_cons, he] at h
        | some child =>
          exact .cons (resolveStep_eq_ok_some_iff.mp he) (ih.mp (by simpa [resolve_cons, he] using h))
    · intro h
      cases h with
      | cons edge tail => simpa [resolve_cons, resolveStep_eq_ok_some_iff.mpr edge] using ih.mpr tail

theorem get?_eq_some_iff : get? root steps = some target ↔ Reaches root steps target := by
  rw [← resolve_eq_ok_some_iff]
  cases h : resolve root steps <;> simp [get?, h]

theorem get?_singleton_key (root : Ast N) (name : String) :
    get? root [.key name] = getMember? root name := by
  cases root with
  | scalar value => rfl
  | list items => rfl
  | map entries =>
    cases h : entries.toEntries.filter (fun e => e.1 == stringUnits name) with
    | nil => simp [get?, resolve, RawJsonPath.resolveBy, RawJsonPath.resolveStepBy, getMember?, h]
    | cons entry tail =>
      cases tail <;>
        simp [get?, resolve, RawJsonPath.resolveBy, RawJsonPath.resolveStepBy, getMember?, h]

theorem resolve_append (root : Ast N) (initial remaining : Steps) :
    resolve root (initial ++ remaining) =
      match resolve root initial with
      | .ok (some child) => resolve child remaining
      | .ok none => .ok none
      | .error e => .error e := by
  induction initial generalizing root with
  | nil => rfl
  | cons step rest ih =>
    cases he : resolveStep root step with
    | error e => simp [resolve_cons, he]
    | ok result => cases result <;> simp [resolve_cons, he, ih]

theorem reaches_append_iff {initial remaining : Steps} :
    Reaches root (initial ++ remaining) target ↔
      ∃ child, Reaches root initial child ∧ Reaches child remaining target := by
  simp only [← resolve_eq_ok_some_iff, resolve_append]
  constructor
  · intro h
    cases hp : resolve root initial with
    | error e => simp [hp] at h
    | ok result =>
      cases result with
      | none => simp [hp] at h
      | some child => exact ⟨child, rfl, by simpa [hp] using h⟩
  · rintro ⟨child, hp, hs⟩
    simpa [hp] using hs

end Silmaril.Proofs.Formats.JsonWire.Path
