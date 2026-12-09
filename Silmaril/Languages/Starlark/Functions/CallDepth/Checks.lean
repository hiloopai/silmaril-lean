module

import Silmaril.Languages.Starlark.Functions.CallDepth.Defs
meta import Silmaril.Languages.Starlark.Functions.CallDepth.Defs

namespace Silmaril.Languages.Starlark.Functions.CallDepth.Checks

private def root : Frame := .user (.module 0) true
private def allowed : Frame := .user (.function 0) true
private def ordinary : Frame := .user (.function 0) false

-- Root identity is disjoint, builtin frames are counted but have no user code,
-- and a fresh closure of an active declaration does not get a fresh code ID.
#guard match enter ordinary #[root, .builtin], enter ordinary #[root, allowed, .builtin] with
  | .ok () s, .error (.reentry (.function 0)) caller =>
    s == #[root, .builtin, ordinary] && caller == #[root, allowed, .builtin]
  | _, _ => false

private def boundary : Stack := (Array.replicate 99999 Frame.builtin).push root
private def binder (stack : Stack) (before : Nat) : EStateM.Result Nat Nat Unit :=
  .error stack.size (before + 1)

-- The guard applies to enabled user code only. It rejects *before* binding
-- and preserves the reached payload, whereas binding faults keep its effects.
#guard match beginCall allowed binder (boundary, 7), beginCall allowed binder (boundary.pop, 7),
    enter .builtin boundary, enter ordinary boundary with
  | .error (.inl (.overflow 100001)) (caller, 7), .error (.inr 100000) (below, 8), .ok () host, .ok () user =>
    caller == boundary && below == boundary.pop && host.size == 100001 && user.size == 100001 &&
      leave host == some (.builtin, boundary) && leave #[] == none
  | _, _, _, _ => false

#guard overflowBytes? (.overflow 100001) == some "Starlark stack overflow".toUTF8
#guard overflowBytes? (.reentry (.function 0)) == none

end Silmaril.Languages.Starlark.Functions.CallDepth.Checks
