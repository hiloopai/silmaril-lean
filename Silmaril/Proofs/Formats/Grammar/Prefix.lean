module

public import Silmaril.Formats.Grammar.Prefix.Defs
import Silmaril.Formats.Tokenization.Thms

public section

namespace Silmaril.Proofs.Formats.Grammar.Prefix

open Silmaril.Formats.Grammar.Prefix
open Silmaril.Formats.Tokenization (Bytes Postfix consumeLiteral_eq_some)

universe u v

variable {α : Type u} {β : Type v} {p : Parser α} {P : Spec α}

theorem literal_models (spelling : Bytes) : Models (literal spelling) (Spec.literal spelling) := by
  intro input value rest
  simp only [literal, Option.map_eq_some_iff, Prod.mk.injEq, consumeLiteral_eq_some,
    Spec.literal, Spec.ofPrefix, Postfix]
  constructor
  · rintro ⟨_, h, rfl, rfl⟩
    exact ⟨_, ⟨rfl, rfl⟩, h⟩
  · rintro ⟨_, ⟨rfl, rfl⟩, h⟩
    exact ⟨_, h, rfl, rfl⟩

theorem satisfy_models (test : UInt8 → Bool) :
    Models (satisfy test) (Spec.satisfy fun b => test b = true) := by
  intro input value rest
  cases input with
  | nil => simp [satisfy, Spec.satisfy, Spec.ofPrefix, Postfix]
  | cons b tail =>
    rw [satisfy]
    unfold Spec.satisfy Spec.ofPrefix Postfix
    constructor
    · intro h
      split at h
      · rename_i hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨[b], ⟨hb, rfl⟩, rfl⟩
      · contradiction
    · rintro ⟨_, ⟨h, rfl⟩, he⟩
      cases he
      simp [h]

theorem take_models (n : Nat) : Models (take n) (Spec.take n) := by
  intro input value rest
  unfold take Spec.take Spec.ofPrefix Postfix
  constructor
  · intro h
    split at h
    · rename_i hn
      rcases Option.some.inj h with ⟨⟩
      exact ⟨_, ⟨List.length_take_of_le hn, rfl⟩, (List.take_append_drop ..).symm⟩
    · contradiction
  · rintro ⟨consumed, ⟨hlen, rfl⟩, rfl⟩
    subst n
    simp

theorem bind_models {next : α → Parser β} {Q : α → Spec β} (hp : Models p P)
    (hn : ∀ a, Models (next a) (Q a)) : Models (bind p next) (Spec.bind P Q) := by
  intro input value rest
  unfold Models at hp hn
  simp only [Silmaril.Formats.Grammar.Prefix.bind, Spec.bind, ← hp, ← hn]
  cases h : p input with
  | none => simp
  | some result =>
    obtain ⟨a, mid⟩ := result
    constructor
    · exact fun hnext => ⟨a, mid, rfl, hnext⟩
    · rintro ⟨_, _, hpair, hnext⟩
      cases Option.some.inj hpair
      exact hnext

theorem failure_iff (hp : Models p P) (input : Bytes) :
    p input = none ↔ ∀ value rest, ¬ P input value rest := by
  constructor
  · intro h value rest hs
    have := (hp input value rest).mpr hs
    simp [h] at this
  · intro h
    cases he : p input with
    | none => rfl
    | some result => exact (h result.1 result.2 ((hp ..).mp he)).elim

theorem orElse_models {q : Unit → Parser α} {Q : Spec α} (hp : Models p P)
    (hq : Models (q ()) Q) : Models (orElse p q) (Spec.orElse P Q) := by
  intro input value rest
  cases h : p input with
  | none =>
    have noLeft := (failure_iff hp input).mp h
    simpa [orElse, h, Spec.orElse, noLeft] using hq input value rest
  | some result =>
    have left := (hp input result.1 result.2).mp h
    have notEmpty : ¬ (∀ a mid, ¬ P input a mid) := fun hempty => hempty _ _ left
    simpa [orElse, h, Spec.orElse, notEmpty] using hp input value rest

private theorem many_sound (hp : Models p P) (input : Bytes) {values : List α} {rest : Bytes}
    (h : many p input = some (values, rest)) : Spec.Many P input values rest := by
  rw [many] at h
  cases he : p input with
  | none =>
    simp only [he, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .stop ((failure_iff hp input).mp he)
  | some result =>
    obtain ⟨value, mid⟩ := result
    simp only [he] at h
    split at h
    · rename_i shorter
      rcases Option.map_eq_some_iff.mp h with ⟨⟨tail, rem⟩, htail, heq⟩
      cases heq
      exact .step ((hp ..).mp he) shorter (many_sound hp mid htail)
    · contradiction
termination_by input.length

theorem many_models (hp : Models p P) : Models (many p) (Spec.Many P) := by
  intro input values rest
  refine ⟨many_sound hp input, ?_⟩
  intro h
  induction h with
  | stop failure => rw [many, (failure_iff hp _).mpr failure]
  | step success shorter _ ih => rw [many]; simp [(hp ..).mpr success, shorter, ih]

theorem observe_iff (hp : Models p P) (input : Bytes) (result : Observation α) :
    observe p input = some result ↔
      P input result.value result.rest ∧
        ∃ consumed, input = consumed ++ result.rest ∧ result.stop = consumed.length := by
  obtain ⟨value, stop, rest⟩ := result
  constructor
  · intro h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨a, mid⟩, hparse, hobs⟩
    change (if input.drop (input.length - mid.length) = mid then
      some (Observation.mk a (input.length - mid.length) mid) else none) = _ at hobs
    split at hobs
    · rename_i suffix
      cases Option.some.inj hobs
      have bound : input.length - rest.length ≤ input.length := Nat.sub_le ..
      refine ⟨(hp ..).mp hparse, input.take (input.length - rest.length), ?_, ?_⟩
      · exact (List.take_append_drop ..).symm.trans (congrArg (_ ++ ·) suffix)
      · exact (List.length_take_of_le bound).symm
    · contradiction
  · rintro ⟨hs, consumed, hinput, rfl⟩
    have hparse := (hp input value rest).mpr hs
    unfold observe
    rw [hparse]
    simp [hinput]

end Silmaril.Proofs.Formats.Grammar.Prefix
