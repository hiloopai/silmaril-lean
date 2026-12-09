module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.Defs
public import Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.Reads

public section

open Silmaril.Languages.Starlark.Lists.GoDictionary.TextHash (Seed)

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple

open Silmaril.Languages.Starlark.Lists (Heap Key Value)
open Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple

def WellBracketed : Nat → Key → Prop
  | 0, _ => False
  | depth + 1, key =>
    (∃ token, key = [token] ∧ token ≠ .openTuple ∧ token ≠ .closeTuple) ∨
      ∃ fields, (∀ child ∈ fields, WellBracketed depth child) ∧ key = pack fields

theorem observe_brackets {seed : Option Seed} (heap : Heap) (depth : Nat) (key : Value) (out : RawObservation)
    (seen : observeAt heap depth key seed = some out) : WellBracketed depth out.code := by
  induction depth generalizing key out with
  | zero => simp [observeAt] at seen
  | succ depth ih =>
    cases key with
    | scalar scalar =>
      simp [observeAt] at seen
      subst out
      exact .inl ⟨_, rfl, by simp, by simp⟩
    | string text =>
      cases seed <;> simp [observeAt] at seen
      subst out
      exact .inl ⟨_, rfl, by simp, by simp⟩
    | tuple address =>
      obtain ⟨_, children, _, _, fields, code, _⟩ := observe_tuple heap depth address out seen
      refine .inr ⟨children.map RawObservation.code, ?_, code⟩
      intro key mem
      obtain ⟨child, inFields, rfl⟩ := List.mem_map.mp mem
      exact fields.all_right (fun k child read => ih k child read) child inFields
    | _ => simp [observeAt] at seen

private theorem brackets_head (depth : Nat) (key : Key) (valid : WellBracketed depth key) :
    ∃ token tail, key = token :: tail ∧ token ≠ .closeTuple := by
  cases depth with
  | zero => exact False.elim valid
  | succ depth =>
    rcases valid with ⟨token, rfl, _, different⟩ | ⟨fields, _, rfl⟩
    · exact ⟨token, [], rfl, different⟩
    · exact ⟨_, _, rfl, by simp⟩

private theorem field_boundaries (depth : Nat)
    (splitKey : ∀ left right, WellBracketed depth left → WellBracketed depth right →
      ∀ xs ys : Key, left ++ xs = right ++ ys → left = right ∧ xs = ys)
    (left right : List Key) (leftValid : ∀ child ∈ left, WellBracketed depth child)
    (rightValid : ∀ child ∈ right, WellBracketed depth child) (xs ys : Key)
    (same : left.flatten ++ .closeTuple :: xs = right.flatten ++ .closeTuple :: ys) :
    left = right ∧ xs = ys := by
  induction left generalizing right xs ys with
  | nil =>
    cases right with
    | nil => exact ⟨rfl, (List.cons.inj same).2⟩
    | cons first later =>
      obtain ⟨token, tail, rfl, different⟩ := brackets_head depth first (rightValid _ (List.mem_cons_self ..))
      simp only [List.flatten_nil, List.nil_append, List.flatten_cons, List.cons_append] at same
      exact (different (List.cons.inj same).1.symm).elim
  | cons first rest ih =>
    cases right with
    | nil =>
      obtain ⟨token, tail, rfl, different⟩ := brackets_head depth first (leftValid _ (List.mem_cons_self ..))
      simp only [List.flatten_nil, List.nil_append, List.flatten_cons, List.cons_append] at same
      exact (different (List.cons.inj same).1).elim
    | cons head tail =>
      simp only [List.flatten_cons, List.append_assoc] at same
      obtain ⟨start, finish⟩ := splitKey first head (leftValid _ (List.mem_cons_self ..))
        (rightValid _ (List.mem_cons_self ..)) _ _ same
      obtain ⟨fields, tails⟩ := ih tail (fun child mem => leftValid child (List.mem_cons_of_mem _ mem)) (fun child mem => rightValid child (List.mem_cons_of_mem _ mem)) xs ys finish
      exact ⟨by rw [start, fields], tails⟩

theorem bracket_prefix (depth : Nat) (left right : Key) (leftValid : WellBracketed depth left)
    (rightValid : WellBracketed depth right) (xs ys : Key) (same : left ++ xs = right ++ ys) :
    left = right ∧ xs = ys := by
  induction depth generalizing left right xs ys with
  | zero => exact False.elim leftValid
  | succ depth ih =>
    rcases leftValid with ⟨a, rfl, leftToken, _⟩ | ⟨left, leftValid, rfl⟩ <;>
      rcases rightValid with ⟨b, rfl, rightToken, _⟩ | ⟨right, rightValid, rfl⟩
    · obtain ⟨head, tail⟩ := List.cons.inj same
      exact ⟨by rw [head], tail⟩
    · exact (leftToken (List.cons.inj same).1).elim
    · exact (rightToken (List.cons.inj same).1.symm).elim
    · have tails := (List.cons.inj same).2
      have blocks : left.flatten ++ .closeTuple :: xs = right.flatten ++ .closeTuple :: ys := by
        change (left.flatten ++ [.closeTuple]) ++ xs = (right.flatten ++ [.closeTuple]) ++ ys at tails
        simpa only [List.append_assoc, List.singleton_append] using tails
      obtain ⟨fields, rest⟩ := field_boundaries depth ih left right leftValid rightValid xs ys blocks
      exact ⟨by rw [fields], rest⟩

theorem pack_injective (depth : Nat) (left right : List Key)
    (leftValid : ∀ child ∈ left, WellBracketed depth child)
    (rightValid : ∀ child ∈ right, WellBracketed depth child)
    (same : pack left = pack right) : left = right :=
  (field_boundaries depth (bracket_prefix depth) left right leftValid rightValid [] [] (List.cons.inj same).2).1

theorem unpack_observed {seed : Option Seed} (heap : Heap) (depth : Nat) {left right : List Value}
    {a b : List RawObservation}
    (seenLeft : Aligned (fun key out => observeAt heap depth key seed = some out) left a)
    (seenRight : Aligned (fun key out => observeAt heap depth key seed = some out) right b) :
    pack (a.map RawObservation.code) = pack (b.map RawObservation.code) ↔
      a.map RawObservation.code = b.map RawObservation.code := by
  have shaped {values : List Value} {results : List RawObservation}
      (seen : Aligned (fun key out => observeAt heap depth key seed = some out) values results) :
      ∀ code ∈ results.map RawObservation.code, WellBracketed depth code := by
    intro code mem
    obtain ⟨item, found, rfl⟩ := List.mem_map.mp mem
    exact seen.all_right (fun k o read => observe_brackets heap depth k o read) item found
  exact ⟨pack_injective depth _ _ (shaped seenLeft) (shaped seenRight), congrArg pack⟩

end Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple
