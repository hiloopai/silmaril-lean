module

public import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoSet.Runtime

inductive Unhashable : Value → Prop where
  | list {address} : Unhashable (.list address)
  | dict {address} : Unhashable (.dict address)
  | set {address} : Unhashable (.set address)
  | range {span} : Unhashable (.range span)

inductive ChecksKey : Value → Except Error Unit → Prop where
  | scalar {value} : ChecksKey (.scalar value) (.ok ())
  | unhashable {key} : Unhashable key → ChecksKey key (.error (.unhashableKey key))
  | excluded {key} : (∀ value, key ≠ .scalar value) → ¬Unhashable key →
      ChecksKey key (.error (.setKeyProfile key))

inductive Observes (heap : Heap) (address : Address) : Except Error (List Value × Bool) → Prop where
  | missing : heap[address]? = none → Observes heap address (.error (.danglingAddress address))
  | wrong {cell : Cell} : heap[address]? = some cell → (∀ values, cell.contents ≠ .set values) →
      Observes heap address (.error (.wrongCellKind address))
  | live {values frozen} : heap[address]? = some ⟨.set values, frozen⟩ → Observes heap address (.ok (values, frozen))

end Silmaril.Languages.Starlark.Lists.GoSet.Runtime

namespace Silmaril.Languages.Starlark.Lists.GoSet.Snapshot

open GoSet.Runtime (ChecksKey Observes inputLimit)

inductive CodesKey : Value → Except Error ScalarKey → Prop where
  | scalar {value} : CodesKey (.scalar value) (.ok (ScalarKey.ofValue value))
  | fault {key error} : ChecksKey key (.error error) → CodesKey key (.error error)

inductive CodesMembers : Nat → List Value → Except Error (List ScalarKey) → Prop where
  | empty {fuel} : CodesMembers fuel [] (.ok [])
  | work {key rest} : CodesMembers 0 (key :: rest) (.error .setWorkLimit)
  | keyFault {fuel key rest error} : CodesKey key (.error error) →
      CodesMembers (fuel + 1) (key :: rest) (.error error)
  | tailFault {fuel key code rest error} : CodesKey key (.ok code) → CodesMembers fuel rest (.error error) →
      CodesMembers (fuel + 1) (key :: rest) (.error error)
  | cons {fuel key code rest codes} : CodesKey key (.ok code) → CodesMembers fuel rest (.ok codes) →
      CodesMembers (fuel + 1) (key :: rest) (.ok (code :: codes))

inductive CodesMembership (heap : Heap) : Nat → List Value → Except Error (List MembershipKey) → Prop where
  | empty {fuel} : CodesMembership heap fuel [] (.ok [])
  | work {key rest} : CodesMembership heap 0 (key :: rest) (.error .setWorkLimit)
  | keyFault {fuel key rest error} : membershipKey heap key = .error error →
      CodesMembership heap (fuel + 1) (key :: rest) (.error error)
  | tailFault {fuel key code rest error} : membershipKey heap key = .ok code →
      CodesMembership heap fuel rest (.error error) → CodesMembership heap (fuel + 1) (key :: rest) (.error error)
  | cons {fuel key code rest codes} : membershipKey heap key = .ok code →
      CodesMembership heap fuel rest (.ok codes) → CodesMembership heap (fuel + 1) (key :: rest) (.ok (code :: codes))

/-- A hit means that an original representative in the reached snapshot has
the same checked key code. Faults precede both hit and miss. -/
inductive Contains (heap : Heap) (address : Address) (key : Value) : Except Error Bool → Prop where
  | readFault {error} : Observes heap address (.error error) → Contains heap address key (.error error)
  | queryFault {members frozen error} : Observes heap address (.ok (members, frozen)) →
      membershipKey heap key = .error error → Contains heap address key (.error error)
  | membersFault {members frozen code error} : Observes heap address (.ok (members, frozen)) →
      membershipKey heap key = .ok code → CodesMembership heap inputLimit members (.error error) → Contains heap address key (.error error)
  | result {members frozen code codes flag} : Observes heap address (.ok (members, frozen)) →
      membershipKey heap key = .ok code → CodesMembership heap inputLimit members (.ok codes) →
      (flag = true ↔ code ∈ codes) → Contains heap address key (.ok flag)

end Silmaril.Languages.Starlark.Lists.GoSet.Snapshot
