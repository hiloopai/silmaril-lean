module

public import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoSet.Snapshot

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet.Runtime

theorem snapshot_observes_iff (heap : Heap) (address : Address) (out : Except Error (List Value × Bool)) :
    Observes heap address out ↔ readCell heap address = out :=
  Proofs.Languages.Starlark.Lists.GoSet.Snapshot.observes_iff heap address out

end Silmaril.Languages.Starlark.Lists.GoSet.Runtime

namespace Silmaril.Languages.Starlark.Lists.GoSet.Snapshot

theorem codesKey_iff (key : Value) (out : Except Error ScalarKey) :
    CodesKey key out ↔ Runtime.keyCode key = out :=
  Proofs.Languages.Starlark.Lists.GoSet.Snapshot.codesKey_iff key out

theorem codesMembers_iff (fuel : Nat) (members : List Value) (out : Except Error (List ScalarKey)) :
    CodesMembers fuel members out ↔ memberCodes fuel members = out :=
  Proofs.Languages.Starlark.Lists.GoSet.Snapshot.codesMembers_iff fuel members out

theorem membershipKey_scalar {heap : Heap} {key : Value} {code : ScalarKey}
    (checked : Runtime.keyCode key = .ok code) : membershipKey heap key = .ok (.scalar code) :=
  Proofs.Languages.Starlark.Lists.GoSet.Snapshot.membershipKey_scalar checked

theorem membershipCodes_scalar {heap : Heap} {fuel : Nat} {members : List Value} {codes : List ScalarKey}
    (checked : CodesMembers fuel members (.ok codes)) :
    membershipCodes heap fuel members = .ok (codes.map MembershipKey.scalar) :=
  Proofs.Languages.Starlark.Lists.GoSet.Snapshot.membershipCodes_scalar checked

theorem codesMembers_bound {fuel : Nat} {members : List Value} {codes : List ScalarKey}
    (valid : CodesMembers fuel members (.ok codes)) : members.length ≤ fuel :=
  Proofs.Languages.Starlark.Lists.GoSet.Snapshot.codesMembers_bound valid

theorem contains_iff (heap : Heap) (address : Address) (key : Value) (out : Except Error Bool) :
    Contains heap address key out ↔ contains heap address key = out :=
  Proofs.Languages.Starlark.Lists.GoSet.Snapshot.contains_iff heap address key out

end Silmaril.Languages.Starlark.Lists.GoSet.Snapshot
