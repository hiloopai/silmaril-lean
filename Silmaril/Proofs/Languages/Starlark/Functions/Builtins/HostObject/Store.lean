module

public import Silmaril.Languages.Starlark.Functions.Builtins.HostObject.Store.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.HostObject.Store

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions.Builtins.HostObject.Store

private theorem put_hit (fields : List (String × Value)) (name : String) (value : Value) :
    (put name value fields).find? (fun entry => entry.1 == name) = some (name, value) := by
  induction fields with
  | nil => simp [put]
  | cons first rest ih =>
    by_cases matchName : (first.1 == name) = true <;> simp [put, matchName, ih]

private theorem put_other (fields : List (String × Value)) (name other : String) (value : Value)
    (ne : name ≠ other) :
    (put name value fields).find? (fun entry => entry.1 == other) = fields.find? (fun entry => entry.1 == other) := by
  induction fields with
  | nil => simp [put, ne]
  | cons first rest ih =>
    by_cases matchName : first.1 = name
    · simp [put, matchName, ne]
    · simp [put, matchName, List.find?_cons, ih]

private theorem check_ok (kind : HostObjectKind) (frozen : Bool) (fields : List (String × Value))
    (name : String) (value : Value) (updated : List (String × Value))
    (accepted : check kind frozen fields name value = .ok updated) : updated = put name value fields := by
  cases kind
  simp only [check] at accepted
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  split at accepted
  · split at accepted <;> contradiction
  · split at accepted
    · contradiction
    · exact (Except.ok.inj accepted).symm

theorem write_error_state (state after : State) (receiver : Value) (name : String) (value : Value) (error : Error)
    (ran : write receiver name value state = .error error after) : after = state := by
  cases receiver <;> try (cases ran; rfl)
  rename_i address
  cases found : state.heap[address]? with
  | none => simp [write, found] at ran; exact ran.2.symm
  | some cell =>
    rcases cell with ⟨contents, frozen⟩
    cases contents <;> simp [write, found] at ran <;> try exact ran.2.symm
    split at ran <;> simp_all

theorem write_live (state : State) (address : Address) (kind : HostObjectKind) (frozen : Bool)
    (fields updated : List (String × Value)) (name : String) (value : Value)
    (live : state.heap[address]? = some ⟨.hostObject kind fields, frozen⟩)
    (accepted : check kind frozen fields name value = .ok updated) :
    let after := { state with heap := state.heap.setIfInBounds address ⟨.hostObject kind updated, frozen⟩ }
    write (.moduleObj address) name value state = .ok () after ∧
    after.heap.objectAttr address name = .ok value ∧
    (∀ other, name ≠ other →
      updated.find? (fun entry => entry.1 == other) = fields.find? (fun entry => entry.1 == other)) ∧
    (∀ other : Address, other ≠ address → after.heap[other]? = state.heap[other]?) := by
  have inside := (Array.getElem?_eq_some_iff.mp live).choose
  have new := Array.getElem?_setIfInBounds_self_of_lt (a := Cell.mk (.hostObject kind updated) frozen) inside
  have eq := check_ok kind frozen fields name value updated accepted
  have hit : updated.find? (fun entry => entry.1 == name) = some (name, value) := by
    rw [eq]
    exact put_hit fields name value
  refine ⟨by simp [write, live, accepted], ?_, ?_, ?_⟩
  · simp [Heap.objectAttr, Heap.objectData, new, hit, bind, Except.bind, pure, Except.pure]
  · intro other ne
    rw [eq]
    exact put_other fields name other value ne
  · intro other ne
    exact Array.getElem?_setIfInBounds_ne (Ne.symm ne)

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.HostObject.Store
