module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

public section

/-! # Flattening conditionals: the one-pass equations

The structural `flattenConditionals` and `flattenSelected` satisfy the equations that
defined them as one-pass `List.flatMap`s. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Flatten

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower

/-! ## The accumulator -/

abbrev Fs := List (Located (ModuleField Loc))

mutual

theorem rev_acc : ∀ (fs : Fs) (acc : Fs),
    flattenConditionalsRev fs acc = flattenConditionalsRev fs [] ++ acc
  | [], acc => rfl
  | f :: fs, acc => by
    rw [flattenConditionalsRev, flattenConditionalsRev, rev_acc fs, located_acc f,
      rev_acc fs (flattenConditionalsLocatedRev f []), List.append_assoc]

theorem located_acc : ∀ (f : Located (ModuleField Loc)) (acc : Fs),
    flattenConditionalsLocatedRev f acc = flattenConditionalsLocatedRev f [] ++ acc
  | ⟨d, l⟩, acc => by
    rw [flattenConditionalsLocatedRev, flattenConditionalsLocatedRev, field_acc l d]

theorem field_acc (l : Loc) : ∀ (d : ModuleField Loc) (acc : Fs),
    flattenConditionalsFieldRev l d acc = flattenConditionalsFieldRev l d [] ++ acc
  | .conditional c th el, acc => by
    rw [flattenConditionalsFieldRev, flattenConditionalsFieldRev, optBlock_acc el,
      block_acc th, optBlock_acc el (flattenConditionalsBlockRev th []), List.append_assoc]
  | .type_ _, _ | .typeAlias .., _ | .func .., _ | .global .., _ | .tag .., _
  | .memory .., _ | .data .., _ | .table .., _ | .elem .., _ | .import_ .., _
  | .importGroup .., _ | .moduleAnnotation _, _ => rfl

theorem block_acc : ∀ (b : Located Fs) (acc : Fs),
    flattenConditionalsBlockRev b acc = flattenConditionalsBlockRev b [] ++ acc
  | ⟨fs, _⟩, acc => by
    rw [flattenConditionalsBlockRev, flattenConditionalsBlockRev, rev_acc fs]

theorem optBlock_acc : ∀ (o : Option (Located Fs)) (acc : Fs),
    flattenConditionalsOptBlockRev o acc = flattenConditionalsOptBlockRev o [] ++ acc
  | none, acc => rfl
  | some b, acc => by
    rw [flattenConditionalsOptBlockRev, flattenConditionalsOptBlockRev, block_acc b]

end

mutual

theorem selRev_acc (sel : Selection) : ∀ (fs : Fs) (acc : Fs),
    flattenSelectedRev sel fs acc = flattenSelectedRev sel fs [] ++ acc
  | [], acc => rfl
  | f :: fs, acc => by
    rw [flattenSelectedRev, flattenSelectedRev, selRev_acc sel fs, selLocated_acc sel f,
      selRev_acc sel fs (flattenSelectedLocatedRev sel f []), List.append_assoc]

theorem selLocated_acc (sel : Selection) : ∀ (f : Located (ModuleField Loc)) (acc : Fs),
    flattenSelectedLocatedRev sel f acc = flattenSelectedLocatedRev sel f [] ++ acc
  | ⟨d, l⟩, acc => by
    rw [flattenSelectedLocatedRev, flattenSelectedLocatedRev, selField_acc sel l d]

theorem selField_acc (sel : Selection) (l : Loc) : ∀ (d : ModuleField Loc) (acc : Fs),
    flattenSelectedFieldRev sel l d acc = flattenSelectedFieldRev sel l d [] ++ acc
  | .conditional c th el, acc => by
    simp only [flattenSelectedFieldRev]
    split
    · exact selBlock_acc sel th acc
    · exact selOptBlock_acc sel el acc
    · rfl
  | .type_ _, _ | .typeAlias .., _ | .func .., _ | .global .., _ | .tag .., _
  | .memory .., _ | .data .., _ | .table .., _ | .elem .., _ | .import_ .., _
  | .importGroup .., _ | .moduleAnnotation _, _ => rfl

theorem selBlock_acc (sel : Selection) : ∀ (b : Located Fs) (acc : Fs),
    flattenSelectedBlockRev sel b acc = flattenSelectedBlockRev sel b [] ++ acc
  | ⟨fs, _⟩, acc => by
    rw [flattenSelectedBlockRev, flattenSelectedBlockRev, selRev_acc sel fs]

theorem selOptBlock_acc (sel : Selection) : ∀ (o : Option (Located Fs)) (acc : Fs),
    flattenSelectedOptBlockRev sel o acc = flattenSelectedOptBlockRev sel o [] ++ acc
  | none, acc => rfl
  | some b, acc => by
    rw [flattenSelectedOptBlockRev, flattenSelectedOptBlockRev, selBlock_acc sel b]

end

theorem flattenConditionals_cons (f : Located (ModuleField Loc)) (fs : Fs) :
    flattenConditionals (f :: fs) =
      (flattenConditionalsLocatedRev f []).reverse ++ flattenConditionals fs := by
  simp only [flattenConditionals, flattenConditionalsRev]
  rw [rev_acc, List.reverse_append]

theorem flattenSelected_cons (sel : Selection) (f : Located (ModuleField Loc)) (fs : Fs) :
    flattenSelected sel (f :: fs) =
      (flattenSelectedLocatedRev sel f []).reverse ++ flattenSelected sel fs := by
  simp only [flattenSelected, flattenSelectedRev]
  rw [selRev_acc, List.reverse_append]

/-! ## The one-pass equations -/

theorem flattenConditionals_eq (fs : List (Located (ModuleField Loc))) :
    flattenConditionals fs = fs.flatMap fun f => match f.desc with
      | .conditional _ th el =>
        flattenConditionals th.desc ++ ((el.map (flattenConditionals ·.desc)).getD [])
      | _ => [f] := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨d, l⟩ := f
    rw [flattenConditionals_cons, ih, List.flatMap_cons]
    congr 1
    cases d with
    | conditional c th el =>
      obtain ⟨ts, tl⟩ := th
      simp only [flattenConditionalsLocatedRev, flattenConditionalsFieldRev]
      rw [optBlock_acc, List.reverse_append]
      rcases el with _ | ⟨es, el⟩ <;>
        simp [flattenConditionalsOptBlockRev, flattenConditionalsBlockRev, flattenConditionals]
    | _ => simp [flattenConditionalsLocatedRev, flattenConditionalsFieldRev]

theorem flattenSelected_eq (sel : Selection) (fs : List (Located (ModuleField Loc))) :
    flattenSelected sel fs = fs.flatMap fun f => match f.desc with
      | .conditional _ th el => match sel f.loc with
        | some true => flattenSelected sel th.desc
        | some false => ((el.map (flattenSelected sel ·.desc)).getD [])
        | none => []
      | _ => [f] := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨d, l⟩ := f
    rw [flattenSelected_cons, ih, List.flatMap_cons]
    congr 1
    cases d with
    | conditional c th el =>
      obtain ⟨ts, tl⟩ := th
      rcases h : sel l with _ | (_ | _) <;> rcases el with _ | ⟨es, el⟩ <;>
        simp [flattenSelectedLocatedRev, flattenSelectedFieldRev, flattenSelectedBlockRev,
          flattenSelectedOptBlockRev, flattenSelected, h]
    | _ => simp [flattenSelectedLocatedRev, flattenSelectedFieldRev]

theorem flattenConditionals_append (a b : List (Located (ModuleField Loc))) :
    flattenConditionals (a ++ b) = flattenConditionals a ++ flattenConditionals b := by
  rw [flattenConditionals_eq, flattenConditionals_eq a, flattenConditionals_eq b,
    List.flatMap_append]

theorem flattenSelected_append (sel : Selection) (a b : List (Located (ModuleField Loc))) :
    flattenSelected sel (a ++ b) = flattenSelected sel a ++ flattenSelected sel b := by
  rw [flattenSelected_eq, flattenSelected_eq sel a, flattenSelected_eq sel b,
    List.flatMap_append]

theorem flattenConditionals_of_hasConditionalField {m : Module Loc}
    (h : hasConditionalField m = false) : flattenConditionals m = m := by
  induction m with
  | nil => rfl
  | cons f fs ih =>
    simp only [hasConditionalField, List.any_cons, Bool.or_eq_false_iff] at h
    obtain ⟨d, l⟩ := f
    rw [flattenConditionals_cons, ih h.2]
    cases d <;> simp_all [flattenConditionalsLocatedRev, flattenConditionalsFieldRev]

theorem flattenSelected_of_hasConditionalField (sel : Selection) {m : Module Loc}
    (h : hasConditionalField m = false) : flattenSelected sel m = m := by
  induction m with
  | nil => rfl
  | cons f fs ih =>
    simp only [hasConditionalField, List.any_cons, Bool.or_eq_false_iff] at h
    obtain ⟨d, l⟩ := f
    rw [flattenSelected_cons, ih h.2]
    cases d <;> simp_all [flattenSelectedLocatedRev, flattenSelectedFieldRev]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Flatten
