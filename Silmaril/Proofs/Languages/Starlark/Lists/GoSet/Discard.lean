module

public import Silmaril.Languages.Starlark.Lists.GoSet.Discard.Operational.Defs
import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoSet

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.GoSet

private theorem erase_absent (query : ScalarKey) (members : List Value) (codes : List ScalarKey)
    (miss : query ∉ codes) : eraseFirst query members codes = none := by
  induction members generalizing codes with
  | nil => cases codes <;> rfl
  | cons first rest ih =>
    cases codes with
    | nil => rfl
    | cons code codes =>
      simp only [List.mem_cons, not_or] at miss
      simp [eraseFirst, miss.1, ih codes miss.2]

private theorem erase_split (query : ScalarKey) (front rest : List Value) (member : Value)
    (before after : List ScalarKey) (align : front.length = before.length) (miss : query ∉ before) :
    eraseFirst query (front ++ member :: rest) (before ++ query :: after) = some (front ++ rest) := by
  induction front generalizing before with
  | nil => cases before <;> simp_all [eraseFirst]
  | cons first front ih =>
    cases before with
    | nil => simp at align
    | cons code before =>
      simp only [List.length_cons, Nat.succ.injEq] at align
      simp only [List.mem_cons, not_or] at miss
      simp [eraseFirst, miss.1, ih before align miss.2]

private theorem erase_total (query : ScalarKey) (members : List Value) (codes : List ScalarKey)
    (aligned : members.length = codes.length) : ∃ next, ErasesFirst query members codes next := by
  induction members generalizing codes with
  | nil =>
    cases codes with
    | nil => exact ⟨none, .absent (by simp)⟩
    | cons => simp at aligned
  | cons first rest ih =>
    cases codes with
    | nil => simp at aligned
    | cons code codes =>
      by_cases hit : query = code
      · subst code
        exact ⟨some rest, .hit (front := []) (before := []) rfl rfl rfl (by simp)⟩
      · obtain ⟨_, tail⟩ := ih codes (by simpa using aligned)
        cases tail with
        | absent miss => exact ⟨none, .absent (by simp [hit, miss])⟩
        | @hit front tail member before after values sorted align miss =>
          exact ⟨some (first :: (front ++ tail)), .hit (front := first :: front) (before := code :: before)
            (congrArg (first :: ·) values) (congrArg (code :: ·) sorted) (congrArg Nat.succ align) (by simp [hit, miss])⟩

theorem erasesFirst_iff (query : ScalarKey) (members : List Value) (codes : List ScalarKey)
    (aligned : members.length = codes.length) (out : Option (List Value)) :
    ErasesFirst query members codes out ↔ eraseFirst query members codes = out := by
  have sound {out} (ran : ErasesFirst query members codes out) : eraseFirst query members codes = out := by
    cases ran with
    | absent miss => exact erase_absent query members codes miss
    | hit values sorted same miss => rw [values, sorted]; exact erase_split query _ _ _ _ _ same miss
  refine ⟨sound, fun equal => ?_⟩
  obtain ⟨_, ran⟩ := erase_total query members codes aligned
  exact ((sound ran).symm.trans equal) ▸ ran

private theorem codes_aligned {fuel : Nat} {members : List Value} {codes : List ScalarKey}
    (checked : Snapshot.CodesMembers fuel members (.ok codes)) : members.length = codes.length := by
  induction members generalizing fuel codes with
  | nil => cases checked; rfl
  | cons first rest ih =>
    cases checked with
    | cons _ tail => simp [ih tail]

private theorem codes_at_split {fuel : Nat} {front rest : List Value} {member : Value}
    {before after : List ScalarKey} {query : ScalarKey} (align : front.length = before.length)
    (checked : Snapshot.CodesMembers fuel (front ++ member :: rest) (.ok (before ++ query :: after))) :
    Snapshot.CodesKey member (.ok query) := by
  induction front generalizing fuel before with
  | nil =>
    cases before with
    | nil => cases checked with | cons key _ => exact key
    | cons => simp at align
  | cons first front ih =>
    cases before with
    | nil => simp at align
    | cons code before =>
      cases checked with | cons _ tail => exact ih (by simpa using align) tail

theorem plansDiscard_iff (members : List Value) (key : Value) (out : Except Error (Option (List Value))) :
    PlansDiscard members key out ↔ planDiscard members key = out := by
  have sound {out} (h : PlansDiscard members key out) : planDiscard members key = out := by
    cases h with
    | keyFault query => simp [planDiscard, (Snapshot.codesKey_iff ..).mp query, bind, Except.bind]
    | snapshotFault query stored =>
      simp [planDiscard, (Snapshot.codesKey_iff ..).mp query, (Snapshot.codesMembers_iff ..).mp stored, bind, Except.bind]
    | result query stored erased =>
      simp [planDiscard, (Snapshot.codesKey_iff ..).mp query, (Snapshot.codesMembers_iff ..).mp stored,
        (erasesFirst_iff _ _ _ (codes_aligned stored) _).mp erased, bind, Except.bind]
  refine ⟨sound, fun equal => ?_⟩
  suffices ∃ result, PlansDiscard members key result by
    obtain ⟨_, ran⟩ := this
    exact ((sound ran).symm.trans equal) ▸ ran
  cases query : Runtime.keyCode key with
  | error => exact ⟨_, .keyFault ((Snapshot.codesKey_iff ..).mpr query)⟩
  | ok code =>
    have query := (Snapshot.codesKey_iff ..).mpr query
    cases stored : Snapshot.memberCodes Runtime.inputLimit members with
    | error => exact ⟨_, .snapshotFault query ((Snapshot.codesMembers_iff ..).mpr stored)⟩
    | ok codes =>
      have stored := (Snapshot.codesMembers_iff ..).mpr stored
      exact ⟨_, .result query stored ((erasesFirst_iff code members codes (codes_aligned stored) _).mpr rfl)⟩

theorem planDiscard_removes_one {members next : List Value} {key : Value}
    (plan : PlansDiscard members key (.ok (some next))) :
    ∃ (front rest : List Value) (member : Value) (query : ScalarKey),
      members = front ++ member :: rest ∧ next = front ++ rest ∧
      Snapshot.CodesKey key (.ok query) ∧ Snapshot.CodesKey member (.ok query) := by
  cases plan with
  | result query stored erased =>
    cases erased with
    | hit members codes align _ =>
      exact ⟨_, _, _, _, members, rfl, query, codes_at_split align (members ▸ codes ▸ stored)⟩

theorem planDiscard_contains {heap : Heap} {address : Address} {members : List Value}
    {frozen : Bool} {key : Value} {next : Option (List Value)}
    (cell : heap[address]? = some ⟨.set members, frozen⟩) (plan : PlansDiscard members key (.ok next)) :
    Snapshot.contains heap address key = .ok next.isSome := by
  cases plan with
  | result query stored erased =>
    have q := Snapshot.membershipKey_scalar (heap := heap) ((Snapshot.codesKey_iff ..).mp query)
    have s := Snapshot.membershipCodes_scalar (heap := heap) stored
    simp only [Snapshot.contains, Runtime.readCell, cell, q, s, bind, Except.bind, Except.ok.injEq,
      List.mem_map, Snapshot.MembershipKey.scalar.injEq, exists_eq_right]
    cases erased with
    | absent miss => simp [miss]
    | hit _ codes _ _ => simp [codes]

theorem discards_iff (state : State) (address : Address) (key : Value) (out : Outcome Value) :
    Discards state address key out ↔ discardAt address key state = out :=
  Runtime.editsMembers_iff state address _ _ (fun members result => plansDiscard_iff members key result) out

theorem discardAt_error_preserves {state final : State} {address : Address} {key : Value} {error : Error}
    (ran : discardAt address key state = .error error final) : final = state := by
  cases (discards_iff ..).mpr ran <;> rfl

theorem discardAt_absent {state : State} {address : Address} {key : Value} {members : List Value}
    (cell : state.heap[address]? = some ⟨.set members, false⟩) (inactive : address ∉ state.iterators)
    (plan : PlansDiscard members key (.ok none)) : discardAt address key state = .ok (.scalar .none) state :=
  (discards_iff ..).mp (.unchanged (.live cell) inactive plan)

theorem discardAt_remove_alias {state : State} {address : Address} {key : Value} {members next : List Value}
    (cell : state.heap[address]? = some ⟨.set members, false⟩) (inactive : address ∉ state.iterators)
    (plan : PlansDiscard members key (.ok (some next))) :
    ∃ final, discardAt address key state = .ok (.scalar .none) final ∧
      next.length + 1 = members.length ∧ final.heap[address]? = some ⟨.set next, false⟩ ∧
      (∀ other, other ≠ address → final.heap[other]? = state.heap[other]?) ∧
      final.heap.size = state.heap.size ∧ final.bindings = state.bindings ∧
      final.slots = state.slots ∧ final.iterators = state.iterators := by
  have ran := (discards_iff ..).mp (.replace (.live cell) inactive plan)
  have inside := (Array.getElem?_eq_some_iff.mp cell).choose
  obtain ⟨front, rest, member, _, before, after, _, _⟩ := planDiscard_removes_one plan
  refine ⟨_, ran, ?_, Array.getElem?_setIfInBounds_self_of_lt inside, ?_, by simp, rfl, rfl, rfl⟩
  · rw [before, after]
    simp
    omega
  · intro other otherNe
    exact Array.getElem?_setIfInBounds_ne (Ne.symm otherNe)

end Silmaril.Proofs.Languages.Starlark.Lists.GoSet
