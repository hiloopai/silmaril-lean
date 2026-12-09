module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.Defs
import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Thms
import Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.Reads
import Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.Encoding

public section

open Silmaril.Languages.Starlark.Lists.GoDictionary.TextHash (Seed)

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple

open Silmaril.Languages.Starlark
open Silmaril.Languages.Starlark.Lists (Heap Key Value)
open Silmaril.Languages.Starlark.Lists.GoDictionary (hashKey storedHash tupleHash)
open Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction (Coherent scalarHash_code scalar_compare)
open Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple

private theorem field_agreement {seed : Option Seed} (heap : Heap) (depth fuel : Nat)
    (each : ∀ left right a b, observeAt heap depth left seed = some a → observeAt heap depth right seed = some b →
      Lists.Comparison.equalAt heap fuel left right = .ok (a.code == b.code) ∧
      (a.code = b.code → a.word = b.word))
    {xs ys : List Lists.Value} {left right : List RawObservation}
    (a : Aligned (fun key out => observeAt heap depth key seed = some out) xs left)
    (b : Aligned (fun key out => observeAt heap depth key seed = some out) ys right) :
    (xs.length = ys.length →
      Lists.Comparison.scan (fun pair => Lists.Comparison.equalAt heap fuel pair.1 pair.2) false (xs.zip ys) =
        .ok (left.map RawObservation.code == right.map RawObservation.code)) ∧
    (left.map RawObservation.code = right.map RawObservation.code →
      left.map RawObservation.word = right.map RawObservation.word) := by
  induction a generalizing ys right with
  | nil => cases b <;> simp [Lists.Comparison.scan]
  | @cons x ox xs left xRead tail ih =>
    cases b with
    | nil => simp
    | @cons y oy ys right yRead rest =>
      have ⟨headCompare, headHash⟩ := each x y ox oy xRead yRead
      have ⟨tailCompare, tailHash⟩ := ih rest
      constructor
      · intro size
        have restSize : xs.length = ys.length := by simpa using size
        by_cases same : ox.code = oy.code
        · simp [Lists.Comparison.scan, headCompare, same, tailCompare restSize]
        · simp [Lists.Comparison.scan, headCompare, same]
      · intro same
        obtain ⟨head, tail⟩ := List.cons.inj same
        simp only [List.map_cons, headHash head, tailHash tail]

theorem compare_observed {seed : Option Seed} (heap : Heap) (depth fuel : Nat) (enough : depth ≤ fuel)
    (left right : Lists.Value) (a b : RawObservation)
    (readLeft : observeAt heap depth left seed = some a) (readRight : observeAt heap depth right seed = some b) :
    Lists.Comparison.equalAt heap fuel left right = .ok (a.code == b.code) ∧
      (a.code = b.code → a.word = b.word) := by
  induction depth generalizing fuel left right a b with
  | zero => simp [observeAt] at readLeft
  | succ depth ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases left with
      | scalar x =>
        simp [observeAt] at readLeft
        subst a
        cases right with
        | scalar y =>
          simp [observeAt] at readRight
          subst b
          constructor
          · exact congrArg Except.ok (scalar_compare x y)
          · intro same
            have code : Lists.ScalarKey.ofValue x = Lists.ScalarKey.ofValue y := by
              simpa using same
            simp only [scalarHash_code, code]
        | string y =>
          cases seed <;> simp [observeAt] at readRight
          subst b
          simp [Lists.Comparison.equalAt, Lists.Comparison.Pair.ofValues]
        | tuple y =>
          obtain ⟨_, _, _, _, _, code, _⟩ := observe_tuple heap depth y b readRight
          simp [Lists.Comparison.equalAt, Lists.Comparison.Pair.ofValues, code, pack]
        | _ => simp [observeAt] at readRight
      | string x =>
        cases seed with
        | none => simp [observeAt] at readLeft
        | some selected =>
          simp [observeAt] at readLeft
          subst a
          cases right with
          | scalar y =>
            simp [observeAt] at readRight
            subst b
            simp [Lists.Comparison.equalAt, Lists.Comparison.Pair.ofValues]
          | string y =>
            simp [observeAt] at readRight
            subst b
            constructor
            · simp [Lists.Comparison.equalAt, Lists.Comparison.Pair.ofValues]
              apply Bool.eq_iff_iff.mpr
              simp
            · intro same
              have equal : x = y := by simpa using same
              subst y
              rfl
          | tuple y =>
            obtain ⟨_, _, _, _, _, code, _⟩ := observe_tuple heap depth y b readRight
            simp [Lists.Comparison.equalAt, Lists.Comparison.Pair.ofValues, code, pack]
          | _ => simp [observeAt] at readRight
      | tuple x =>
        obtain ⟨xs, left, _, cellX, fieldsX, codeX, wordX⟩ := observe_tuple heap depth x a readLeft
        cases right with
        | scalar y =>
          simp [observeAt] at readRight
          subst b
          simp [Lists.Comparison.equalAt, Lists.Comparison.Pair.ofValues, codeX, pack]
        | string y =>
          cases seed <;> simp [observeAt] at readRight
          subst b
          simp [Lists.Comparison.equalAt, Lists.Comparison.Pair.ofValues, codeX, pack]
        | tuple y =>
          obtain ⟨ys, right, _, cellY, fieldsY, codeY, wordY⟩ := observe_tuple heap depth y b readRight
          have encoded : a.code = b.code ↔ left.map RawObservation.code = right.map RawObservation.code := by
            rw [codeX, codeY]
            exact unpack_observed heap depth fieldsX fieldsY
          have codeTest : (a.code == b.code) =
              (left.map RawObservation.code == right.map RawObservation.code) :=
            Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using encoded)
          have ⟨readFields, sameWord⟩ := field_agreement heap depth fuel (ih fuel (by omega)) fieldsX fieldsY
          constructor
          · simp only [Lists.Comparison.equalAt, Lists.Comparison.Pair.ofValues,
              Lists.Comparison.SequenceKind.elements, Lists.Heap.tupleFields, cellX, cellY,
              bind, Except.bind, pure, Except.pure]
            by_cases size : xs.length = ys.length
            · simp only [ite_eq_left size, codeTest]
              exact readFields size
            · have different : a.code ≠ b.code := by
                intro same
                have lengths := congrArg List.length (encoded.mp same)
                simp only [List.length_map] at lengths
                exact size (fieldsX.length_eq.trans (lengths.trans fieldsY.length_eq.symm))
              simp [size, different]
          · intro same
            rw [wordX, wordY, sameWord (encoded.mp same)]
        | _ => simp [observeAt] at readRight
      | _ => simp [observeAt] at readLeft

private theorem admitted_raw {seed : Option Seed} {heap : Heap} {key : Lists.Value}
    {out : Lists.GoDictionary.Abstraction.KeyObservation} (admitted : profileWith heap seed key = some out) :
    ∃ raw, observeAt heap (budget heap) key seed = some raw ∧ out = ⟨raw.code, storedHash raw.word⟩ := by
  cases observation : observeAt heap (budget heap) key seed with
  | none => simp [profileWith, observation] at admitted
  | some raw => exact ⟨raw, rfl, by simpa [profileWith, observation] using admitted.symm⟩

theorem coherent_of_stable {seed : Option Seed} (before after : Heap) (stable : StableReads before after) :
    Coherent after (profileWith before seed) seed := by
  have budgetHash : budget before ≤ after.size + 1 :=
    Nat.le_trans (Nat.min_le_right ..) (by have := stable.size; omega)
  have budgetCompare : budget before ≤ Lists.Comparison.defaultDepth := Nat.min_le_left ..
  have reached (key : Lists.Value) (out : Lists.GoDictionary.Abstraction.KeyObservation)
      (admitted : profileWith before seed key = some out) :
      ∃ raw, observeAt after (budget before) key seed = some raw ∧ out = ⟨raw.code, storedHash raw.word⟩ := by
    obtain ⟨raw, seen, rfl⟩ := admitted_raw admitted
    exact ⟨raw, observe_stable before after stable _ _ (Nat.le_refl _) key raw seen, rfl⟩
  constructor
  · intro key out admitted
    obtain ⟨raw, seen, rfl⟩ := reached key out admitted
    exact observe_canonical after (budget before) key raw seen
  · intro key out admitted
    obtain ⟨raw, seen, rfl⟩ := reached key out admitted
    exact ⟨raw.word, observe_hash after (budget before) _ budgetHash key raw seen, rfl⟩
  · intro left right a b first second _
    obtain ⟨rawA, seenA, rfl⟩ := reached left a first
    obtain ⟨rawB, seenB, rfl⟩ := reached right b second
    exact (compare_observed after (budget before) _ budgetCompare left right rawA rawB seenA seenB).1
  · intro left right a b first second same
    obtain ⟨rawA, seenA, rfl⟩ := reached left a first
    obtain ⟨rawB, seenB, rfl⟩ := reached right b second
    exact congrArg storedHash
      ((compare_observed after (budget before) _ budgetCompare left right rawA rawB seenA seenB).2 same)

theorem profile_retains {seed : Option Seed} (before after : Heap) (stable : StableReads before after)
    (key : Lists.Value) (out : Lists.GoDictionary.Abstraction.KeyObservation)
    (admitted : profileWith before seed key = some out) : profileWith after seed key = some out := by
  obtain ⟨raw, seen, rfl⟩ := admitted_raw admitted
  have enough : budget before ≤ budget after := by unfold budget; have := stable.size; omega
  simp [profileWith, observe_stable before after stable _ _ enough key raw seen]

end Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple
