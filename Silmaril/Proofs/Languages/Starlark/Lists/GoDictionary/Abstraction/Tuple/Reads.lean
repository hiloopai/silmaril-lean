module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.Defs

public section

open Silmaril.Languages.Starlark.Lists.GoDictionary.TextHash (Seed)

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple

open Silmaril.Languages.Starlark.Lists (Heap Value Key State Address)
open Silmaril.Languages.Starlark.Lists.GoDictionary (hashAt tupleHash)
open Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple

inductive Aligned {α β : Type} (rel : α → β → Prop) : List α → List β → Prop where
  | nil : Aligned rel [] []
  | cons {x : α} {y : β} {xs : List α} {ys : List β} :
      rel x y → Aligned rel xs ys → Aligned rel (x :: xs) (y :: ys)

theorem aligned_mapM {α β : Type} (f : α → Option β) (xs : List α) (ys : List β) :
    Aligned (fun x y => f x = some y) xs ys ↔ xs.mapM f = some ys := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro h
      cases h
      rfl
    · intro h
      have eq : ys = [] := Option.some.inj h.symm
      subst ys
      exact .nil
  | cons x xs ih =>
    constructor
    · intro h
      cases h with
      | cons head tail => simp [List.mapM_cons, head, (ih _).mp tail]
    · intro run
      cases first : f x with
      | none => simp [List.mapM_cons, first] at run
      | some y =>
        cases rest : xs.mapM f with
        | none => simp [List.mapM_cons, first, rest] at run
        | some ys' =>
          simp [List.mapM_cons, first, rest] at run
          subst ys
          exact .cons first ((ih _).mpr rest)

theorem Aligned.length_eq {α β : Type} {rel : α → β → Prop} {xs : List α} {ys : List β}
    (aligned : Aligned rel xs ys) : xs.length = ys.length := by
  induction aligned with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Aligned.imp {α β : Type} {rel next : α → β → Prop} {xs : List α} {ys : List β}
    (aligned : Aligned rel xs ys) (each : ∀ x y, rel x y → next x y) : Aligned next xs ys := by
  induction aligned with
  | nil => exact .nil
  | cons here _ ih => exact .cons (each _ _ here) ih

theorem Aligned.all_right {α β : Type} {rel : α → β → Prop} {test : β → Prop} {xs : List α} {ys : List β}
    (aligned : Aligned rel xs ys) (each : ∀ x y, rel x y → test y) : ∀ y ∈ ys, test y := by
  induction aligned with
  | nil => simp
  | cons here _ ih =>
    intro y member
    rcases List.mem_cons.mp member with rfl | tail
    · exact each _ _ here
    · exact ih y tail

theorem Aligned.mapM_except {α β γ err : Type} {rel : α → β → Prop} {xs : List α} {ys : List β}
    (aligned : Aligned rel xs ys) (f : α → Except err γ) (g : β → γ)
    (each : ∀ x y, rel x y → f x = .ok (g y)) : xs.mapM f = .ok (ys.map g) := by
  induction aligned with
  | nil => rfl
  | cons head _ ih => simp [List.mapM_cons, each _ _ head, ih, bind, Except.bind, pure, Except.pure]

theorem observe_tuple {seed : Option Seed} (heap : Heap) (depth : Nat) (address : Address) (out : RawObservation)
    (seen : observeAt heap (depth + 1) (.tuple address) seed = some out) :
    ∃ fields children frozen, heap[address]? = some ⟨.tuple fields (some out.code), frozen⟩ ∧
      Aligned (fun key child => observeAt heap depth key seed = some child) fields children ∧
      out.code = pack (children.map RawObservation.code) ∧
      out.word = tupleHash (children.map RawObservation.word) := by
  cases read : heap[address]? with
  | none => simp [observeAt, read] at seen
  | some cell =>
    rcases cell with ⟨contents, frozen⟩
    cases contents with
    | tuple fields cache =>
      cases cache with
      | none => simp [observeAt, read] at seen
      | some code =>
        cases readChildren : fields.mapM (fun field => observeAt heap depth field seed) with
        | none => simp [observeAt, read, readChildren] at seen
        | some children =>
          by_cases same : code = pack (children.map RawObservation.code)
          · have eq : ⟨code, tupleHash (children.map RawObservation.word)⟩ = out := by
              simpa [observeAt, read, readChildren, same] using seen
            subst out
            exact ⟨fields, children, frozen, rfl, (aligned_mapM ..).mpr readChildren, same, rfl⟩
          · simp [observeAt, read, readChildren, same] at seen
    | list | dict | set | binding | function | boundSearch | moduleObj | hostObject => simp [observeAt, read] at seen

theorem observe_canonical {seed : Option Seed} (heap : Heap) (depth : Nat) (key : Value) (out : RawObservation)
    (seen : observeAt heap depth key seed = some out) :
    ({ heap := heap } : State).keyOf key = .ok out.code := by
  cases depth with
  | zero => simp [observeAt] at seen
  | succ depth =>
    cases key with
    | scalar value =>
      simp [observeAt] at seen
      subst out
      rfl
    | string text =>
      cases seed <;> simp [observeAt] at seen
      subst out
      rfl
    | tuple address =>
      obtain ⟨_, _, _, cell, _, _, _⟩ := observe_tuple heap depth address out seen
      simp [State.keyOf, cell]
    | _ => simp [observeAt] at seen

theorem observe_stable {seed : Option Seed} (before after : Heap) (stable : StableReads before after) (depth fuel : Nat)
    (enough : depth ≤ fuel) (key : Value) (out : RawObservation)
    (seen : observeAt before depth key seed = some out) : observeAt after fuel key seed = some out := by
  induction depth generalizing fuel key out with
  | zero => simp [observeAt] at seen
  | succ depth ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases key with
      | scalar _ | string _ => simpa only [observeAt] using seen
      | tuple address =>
        obtain ⟨fields, children, frozen, cell, inspected, code, word⟩ :=
          observe_tuple before depth address out seen
        obtain ⟨flag, still⟩ := stable.tuples address fields (some out.code) frozen cell
        have same := (aligned_mapM (fun field => observeAt after fuel field seed) fields children).mp
          (inspected.imp fun k child read => ih fuel (by omega) k child read)
        rw [observeAt]
        simp [still, same, code, ← word]
        cases out
        simp_all
      | _ => simp [observeAt] at seen

theorem observe_hash {seed : Option Seed} (heap : Heap) (depth fuel : Nat) (enough : depth ≤ fuel) (key : Value)
    (out : RawObservation) (seen : observeAt heap depth key seed = some out) :
    hashAt heap fuel key seed = .ok out.word := by
  induction depth generalizing fuel key out with
  | zero => simp [observeAt] at seen
  | succ depth ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases key with
      | scalar value =>
        simp [observeAt] at seen
        subst out
        rfl
      | string text =>
        cases seed <;> simp [observeAt] at seen
        subst out
        rfl
      | tuple address =>
        obtain ⟨fields, children, _, cell, inspected, _, word⟩ :=
          observe_tuple heap depth address out seen
        have words := inspected.mapM_except (fun field => hashAt heap fuel field seed) RawObservation.word
          (fun k child read => ih fuel (by omega) k child read)
        simp [hashAt, Heap.tupleFields, cell, words, word, bind, Except.bind, Except.mapError, pure, Except.pure]
      | _ => simp [observeAt] at seen

end Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple
