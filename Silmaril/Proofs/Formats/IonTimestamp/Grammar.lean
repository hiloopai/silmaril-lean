module

public import Silmaril.Formats.IonTimestamp.Grammar

public section

namespace Silmaril.Proofs.Formats.IonTimestamp

open Silmaril.Formats.IonTimestamp (Grammar)
open Silmaril.Formats.IonTimestamp.Grammar

variable {Token α : Type}

private theorem runOfMatches {production : Grammar Token α} {input rest : List Token} {value : α}
    (h : Matches production input value rest) : production.run input = some (value, rest) := by
  induction h with
  | pure | peek | token => rfl
  | take chunk rest length =>
    subst_vars
    simp [run]
  | span test chunk rest included stopped =>
    have endOfSpan : rest.takeWhile test = [] ∧ rest.dropWhile test = rest := by
      cases rest with
      | nil => simp
      | cons t tail => simp [stopped t rfl]
    simp [run, List.takeWhile_append_of_pos included, List.dropWhile_append_of_pos included,
      endOfSpan.1, endOfSpan.2]
  | bind left right ihLeft ihRight =>
    simp [run, ihLeft, ihRight]

private theorem matchesOfRun (production : Grammar Token α) (input : List Token)
    (value : α) (rest : List Token) (h : production.run input = some (value, rest)) :
    Matches production input value rest := by
  induction production generalizing input rest with
  | pure =>
    simp [run] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .pure ..
  | fail => simp [run] at h
  | peek =>
    simp [run] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .peek ..
  | token =>
    cases input with
    | nil => simp [run] at h
    | cons t tail =>
      simp [run] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .token ..
  | take count =>
    simp only [run] at h
    split at h
    next length =>
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      have hMatch := Matches.take (input.take count) (input.drop count) length
      simpa only [List.take_append_drop] using hMatch
    next => contradiction
  | span test =>
    simp [run] at h
    obtain ⟨rfl, rfl⟩ := h
    have included : ∀ t ∈ input.takeWhile test, test t = true :=
      List.all_eq_true.mp List.all_takeWhile
    have stopped : ∀ t, (input.dropWhile test).head? = some t → test t = false := by
      intro t ht
      simpa [ht] using List.head?_dropWhile_not test input
    simpa only [List.takeWhile_append_dropWhile] using Matches.span test _ _ included stopped
  | bind first next ihFirst ihNext =>
    change (first.run input).bind (fun pair => (next pair.1).run pair.2) = _ at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨⟨firstValue, middle⟩, hFirst, hNext⟩ := h
    exact .bind (ihFirst input firstValue middle hFirst) (ihNext firstValue middle value rest hNext)

theorem run_iff {production : Grammar Token α} {input rest : List Token} {value : α} :
    production.run input = some (value, rest) ↔ Matches production input value rest :=
  ⟨matchesOfRun production input value rest, runOfMatches⟩

theorem exact_iff {production : Grammar Token α} {input : List Token} {value : α} :
    production.exact input = some value ↔ Matches production input value [] := by
  rw [← run_iff]
  unfold exact
  cases h : production.run input with
  | none => simp
  | some result =>
    obtain ⟨other, rest⟩ := result
    cases rest <;> simp

theorem matches_split {production : Grammar Token α} {input rest : List Token} {value : α}
    (h : Matches production input value rest) : ∃ consumed, input = consumed ++ rest := by
  induction h with
  | pure | peek => exact ⟨[], rfl⟩
  | token t _ => exact ⟨[t], rfl⟩
  | take chunk _ _ | span _ chunk _ _ _ => exact ⟨chunk, rfl⟩
  | bind left right ihLeft ihRight =>
    obtain ⟨before, rfl⟩ := ihLeft
    obtain ⟨after, rfl⟩ := ihRight
    exact ⟨before ++ after, List.append_assoc .. |>.symm⟩

end Silmaril.Proofs.Formats.IonTimestamp
