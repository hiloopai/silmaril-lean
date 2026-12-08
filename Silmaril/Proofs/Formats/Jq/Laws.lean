module

public import Silmaril.Formats.Jq.Defs

/-!
# Proof module for `Silmaril.Formats.Jq`

Algebraic proofs for `Outcome` sequencing and `jq` filter evaluation laws.
Imported privately by `Silmaril.Formats.Jq.Thms`.

A Silmaril addition.
-/

@[expose] public section

namespace Silmaril.Proofs.Formats.Jq

open Silmaril.Formats.Jq

theorem append_empty_left {V : Type} (a : Outcome V) :
    Outcome.empty.append a = a := by
  cases a
  simp [Outcome.empty, Outcome.append]

theorem append_empty_right {V : Type} (a : Outcome V) :
    a.append Outcome.empty = a := by
  cases a with
  | mk outs err =>
    cases err <;> simp [Outcome.empty, Outcome.append]

theorem append_assoc {V : Type} (a b c : Outcome V) :
    (a.append b).append c = a.append (b.append c) := by
  cases a with
  | mk oa ea =>
    cases ea with
    | some e => simp [Outcome.append]
    | none =>
      cases b with
      | mk ob eb =>
        cases eb <;> simp [Outcome.append, List.append_assoc]

theorem flatMapList_append {V W : Type} (f : V → Outcome W) (xs ys : List V) :
    Outcome.flatMapList f (xs ++ ys) =
      (Outcome.flatMapList f xs).append (Outcome.flatMapList f ys) := by
  induction xs with
  | nil => simp [Outcome.flatMapList, append_empty_left]
  | cons x xs ih =>
    simp [Outcome.flatMapList, ih, append_assoc]

theorem flatMapList_pure {V : Type} (xs : List V) :
    Outcome.flatMapList Outcome.pure xs = Outcome.ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [Outcome.flatMapList, Outcome.pure, Outcome.ok, Outcome.append, ih]

theorem bind_pure_left {V W : Type} (x : V) (f : V → Outcome W) :
    (Outcome.pure x).bind f = f x := by
  simp [Outcome.pure, Outcome.bind, Outcome.flatMapList, append_empty_right]
  cases h : f x with
  | mk outs err =>
    cases err <;> rfl

theorem bind_pure_right {V : Type} (a : Outcome V) :
    a.bind Outcome.pure = a := by
  cases a with
  | mk outs err =>
    simp [Outcome.bind, flatMapList_pure, Outcome.ok]

theorem bind_append {V W : Type} (a b : Outcome V) (f : V → Outcome W) :
    (a.append b).bind f = (a.bind f).append (b.bind f) := by
  cases a with
  | mk oa ea =>
    cases ea with
    | some e =>
      simp only [Outcome.append, Outcome.bind]
      cases h : Outcome.flatMapList f oa with
      | mk fo fe =>
        cases fe <;> simp
    | none =>
      cases b with
      | mk ob eb =>
        simp only [Outcome.append, Outcome.bind, flatMapList_append]
        cases ha : Outcome.flatMapList f oa with
        | mk foa fea =>
          cases fea with
          | some e => simp
          | none =>
            cases hb : Outcome.flatMapList f ob with
            | mk fob feb =>
              cases feb <;> simp

theorem flatMapList_bind {U V W : Type} (xs : List U)
    (f : U → Outcome V) (g : V → Outcome W) :
    (Outcome.flatMapList f xs).bind g =
      Outcome.flatMapList (fun x => (f x).bind g) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [Outcome.flatMapList, bind_append, ih]

theorem bind_eq {V W : Type} (a : Outcome V) (f : V → Outcome W) :
    a.bind f =
      let res := Outcome.flatMapList f a.outputs
      match res.error? with
      | some e => { outputs := res.outputs, error? := some e }
      | none => { outputs := res.outputs, error? := a.error? } := rfl

theorem bind_assoc {U V W : Type} (a : Outcome U)
    (f : U → Outcome V) (g : V → Outcome W) :
    (a.bind f).bind g = a.bind (fun x => (f x).bind g) := by
  cases a with
  | mk oa ea =>
    rw [bind_eq (Outcome.mk oa ea) (fun x => (f x).bind g)]
    rw [← flatMapList_bind oa f g]
    dsimp only [Outcome.bind]
    cases Outcome.flatMapList f oa with
    | mk fo fe =>
      cases fe with
      | some e =>
        cases Outcome.flatMapList g fo with
        | mk go ge =>
          cases ge <;> rfl
      | none =>
        cases Outcome.flatMapList g fo with
        | mk go ge =>
          cases ge <;> rfl

end Silmaril.Proofs.Formats.Jq
