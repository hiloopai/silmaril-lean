module

public import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Operational.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoSet.Snapshot

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.GoSet.Runtime
open Silmaril.Languages.Starlark.Lists.GoSet.Snapshot

private theorem observes_eq {heap address out} (read : Observes heap address out) : readCell heap address = out := by
  cases read with
  | missing found | live found => simp [readCell, found]
  | wrong found wrong =>
    rename_i cell
    rcases cell with ⟨contents, frozen⟩
    cases contents with
    | set values => exact (wrong values rfl).elim
    | _ => simp [readCell, found]

theorem observes_iff (heap : Heap) (address : Address) (out : Except Error (List Value × Bool)) :
    Observes heap address out ↔ readCell heap address = out := by
  refine ⟨observes_eq, fun eq => eq ▸ ?_⟩
  cases found : heap[address]? with
  | none => simpa [readCell, found] using Observes.missing found
  | some cell =>
    rcases cell with ⟨contents, frozen⟩
    cases contents with
    | set => simpa [readCell, found] using Observes.live found
    | _ => simpa [readCell, found] using Observes.wrong found (by simp)

theorem codesKey_iff (key : Value) (out : Except Error ScalarKey) :
    CodesKey key out ↔ keyCode key = out := by
  constructor
  · intro coded
    cases coded with
    | scalar => rfl
    | fault rejected =>
      cases rejected with
      | unhashable h => cases h <;> rfl
      | excluded nscalar nhash =>
        cases key with
        | scalar v => exact (nscalar v rfl).elim
        | _ => first | rfl | exact (nhash .list).elim | exact (nhash .dict).elim |
            exact (nhash .set).elim | exact (nhash .range).elim
  · intro eq
    subst out
    cases key with
    | scalar => exact .scalar
    | list => exact .fault (.unhashable .list)
    | dict => exact .fault (.unhashable .dict)
    | set => exact .fault (.unhashable .set)
    | range => exact .fault (.unhashable .range)
    | _ => exact .fault (.excluded (by simp) (fun impossible => by cases impossible))

private theorem members_eq {fuel members out} (run : CodesMembers fuel members out) :
    memberCodes fuel members = out := by
  induction run with
  | empty => simp [memberCodes]
  | work => rfl
  | keyFault q => simp [memberCodes, (codesKey_iff ..).mp q, bind, Except.bind]
  | tailFault q _ ih | cons q _ ih => simp [memberCodes, (codesKey_iff ..).mp q, ih, bind, Except.bind]

private theorem members_run (fuel : Nat) (members : List Value) : CodesMembers fuel members (memberCodes fuel members) := by
  induction fuel generalizing members with
  | zero => cases members with
    | nil => exact .empty
    | cons => exact .work
  | succ fuel ih =>
    cases members with
    | nil => exact .empty
    | cons key rest =>
      cases q : keyCode key with
      | error => simpa [memberCodes, q, bind, Except.bind] using
          CodesMembers.keyFault (fuel := fuel) (rest := rest) ((codesKey_iff ..).mpr q)
      | ok code =>
        have tail := ih rest
        cases r : memberCodes fuel rest with
        | error => simpa [memberCodes, q, r, bind, Except.bind] using
            CodesMembers.tailFault ((codesKey_iff ..).mpr q) (r ▸ tail)
        | ok codes => simpa [memberCodes, q, r, bind, Except.bind] using
            CodesMembers.cons ((codesKey_iff ..).mpr q) (r ▸ tail)

theorem codesMembers_iff (fuel : Nat) (members : List Value) (out : Except Error (List ScalarKey)) :
    CodesMembers fuel members out ↔ memberCodes fuel members = out :=
  ⟨members_eq, fun eq => eq ▸ members_run fuel members⟩

private theorem membership_eq {heap : Heap} {fuel : Nat} {members : List Value}
    {out : Except Error (List MembershipKey)} (ran : CodesMembership heap fuel members out) :
    membershipCodes heap fuel members = out := by
  induction ran with
  | empty => simp [membershipCodes]
  | work => rfl
  | keyFault key => simp [membershipCodes, key, bind, Except.bind]
  | tailFault key _ ih | cons key _ ih => simp [membershipCodes, key, ih, bind, Except.bind]

private theorem membership_run (heap : Heap) (fuel : Nat) (members : List Value) :
    CodesMembership heap fuel members (membershipCodes heap fuel members) := by
  induction fuel generalizing members with
  | zero => cases members with
    | nil => exact .empty
    | cons => exact .work
  | succ fuel ih =>
    cases members with
    | nil => exact .empty
    | cons key rest =>
      cases head : membershipKey heap key with
      | error => simpa [membershipCodes, head, bind, Except.bind] using
          (CodesMembership.keyFault (fuel := fuel) (rest := rest) head)
      | ok code =>
        have tail := ih rest
        cases checked : membershipCodes heap fuel rest with
        | error => simpa [membershipCodes, head, checked, bind, Except.bind] using
            (CodesMembership.tailFault head (checked ▸ tail))
        | ok codes => simpa [membershipCodes, head, checked, bind, Except.bind] using
            (CodesMembership.cons head (checked ▸ tail))

theorem contains_iff (heap : Heap) (address : Address) (key : Value) (out : Except Error Bool) :
    Contains heap address key out ↔ contains heap address key = out := by
  constructor
  · intro run
    cases run with
    | readFault read => simp [contains, observes_eq read, bind, Except.bind]
    | queryFault read q => simp [contains, observes_eq read, q, bind, Except.bind]
    | membersFault read q scan =>
      simp [contains, observes_eq read, q, membership_eq scan, bind, Except.bind]
    | result read q scan hit =>
      simp [contains, observes_eq read, q, membership_eq scan, bind, Except.bind,
        Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans hit.symm)]
  · intro eq
    subst out
    cases read : readCell heap address with
    | error => simpa [contains, read, bind, Except.bind] using
        Contains.readFault (key := key) ((observes_iff ..).mpr read)
    | ok pair =>
      obtain ⟨members, frozen⟩ := pair
      have obs := (observes_iff ..).mpr read
      cases q : membershipKey heap key with
      | error => simpa [contains, read, q, bind, Except.bind] using Contains.queryFault obs q
      | ok code =>
        have scan := membership_run heap inputLimit members
        cases r : membershipCodes heap inputLimit members with
        | error => simpa [contains, read, q, r, bind, Except.bind] using Contains.membersFault obs q (r ▸ scan)
        | ok codes => simpa [contains, read, q, r, bind, Except.bind] using
            Contains.result obs q (r ▸ scan) decide_eq_true_iff

theorem membershipKey_scalar {heap : Heap} {key : Value} {code : ScalarKey}
    (checked : keyCode key = .ok code) : membershipKey heap key = .ok (.scalar code) := by
  cases key <;> cases checked <;> rfl

theorem membershipCodes_scalar {heap : Heap} {fuel : Nat} {members : List Value} {codes : List ScalarKey}
    (checked : CodesMembers fuel members (.ok codes)) :
    membershipCodes heap fuel members = .ok (codes.map MembershipKey.scalar) := by
  induction members generalizing fuel codes with
  | nil => cases checked; simp [membershipCodes]
  | cons head tail ih =>
    cases checked with
    | cons key rest =>
      simp [membershipCodes, membershipKey_scalar ((codesKey_iff ..).mp key), ih rest, bind, Except.bind]

theorem codesMembers_bound {fuel : Nat} {members : List Value} {codes : List ScalarKey}
    (valid : CodesMembers fuel members (.ok codes)) : members.length ≤ fuel := by
  induction members generalizing fuel codes with
  | nil => simp
  | cons first rest ih =>
    cases valid with
    | cons _ checked => simpa using Nat.succ_le_succ (ih checked)

end Silmaril.Proofs.Languages.Starlark.Lists.GoSet.Snapshot
