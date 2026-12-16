module

public import Silmaril.Prelude.CUnion.Defs
import Silmaril.Prelude.CUnion.Derive
meta import Lean.Elab.Command

/-! Malformed declarations must leave no partial union API. -/

inductive Msg where
  | x (v : UInt8)
  | y (v : UInt32)

/-- error: duplicate tag 7 -/
#guard_msgs in
attribute [c_union tagged UInt8 [7,7]] Msg

#check_failure Msg.variant
#check_failure Msg.payload

/-- error: tag 256 out of range for UInt8 -/
#guard_msgs in
attribute [c_union tagged UInt8 [0,256]] Msg

/-- error: tag -129 out of range for Int8 -/
#guard_msgs in
attribute [c_union tagged Int8 [-129,0]] Msg

/-- error: expected 2 tag values in constructor order -/
#guard_msgs in
attribute [c_union tagged Int16 [1]] Msg

/-- error: missing tag for 'x' -/
#guard_msgs in
attribute [c_union tagged UInt8 (y = 2)] Msg

/-- error: expected an 8, 16, 32 or 64 bit signed or unsigned integer tag -/
#guard_msgs in
attribute [c_union tagged Float [1,2]] Msg

/-- error: 'Bad.bad' requires CLayout.HasType Nat -/
#guard_msgs in
@[c_union] inductive Bad where
  | bad (x : Nat)

/-- error: c_union requires a nonempty, nonrecursive, monomorphic inductive in Type -/
#guard_msgs in
@[c_union] inductive Recursive where
  | done
  | more (r : Recursive)

/-- error: 'Dep.mk' requires independent data fields in Type -/
#guard_msgs in
@[c_union] inductive Dep where
  | mk (x : UInt8) (y : Fin x.toNat)

namespace Silmaril.CUnion.Diagnostics

public inductive PublicArms where | a.b | c.b | «a.b»

/-- error: unknown constructor 'b' -/
#guard_msgs in
attribute [c_union tagged UInt8 (b = 31, «a.b» = 2)] PublicArms

/-- error: duplicate constructor 'a.b' -/
#guard_msgs in
attribute [c_union tagged UInt8 (a.b = 1, a.b = 2)] PublicArms

private inductive Shadow where | b | a.b | «a.b»

/-- error: missing tag for 'a.b' -/
#guard_msgs in
attribute [c_union tagged UInt8 (b = 1, «a.b» = 2)] Shadow

private inductive Quoted where | «a.b»

/-- error: unknown constructor 'a.b' -/
#guard_msgs in
attribute [c_union tagged UInt8 (a.b = 2)] Quoted

public inductive Clash where | item (n : UInt8)
public def Clash.reflectedFields := 19

/-- error: name 'Silmaril.CUnion.Diagnostics.Clash.reflectedFields' already exists -/
#guard_msgs in
attribute [c_union tagged UInt8 [7]] Clash

-- Check actual declaration names (including private prefixes), even if a
-- declaration would fail to elaborate or an asynchronous task left an axiom.
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for t in [``Msg, ``PublicArms, ``Shadow, ``Quoted, ``Clash] do
    for suffix in [`variant, `reflectedArms, `payload, `tags, `tagValue, `record, `instHasType,
        `instHasNames, `instHasLayout, `instHasLayoutTree, `instHasLayoutTreeIn, `reflectedFields, `instHasShape,
        `instArmInfo, `instChildren, `instHasBinding, `instHasBindingIn, `instCTypeLike,
        `instCTypeLikeIn] do
      if t == ``Clash && suffix == `reflectedFields then continue
      if env.contains (t ++ suffix) then throwError "failed derivation left {t ++ suffix}"

attribute [c_union tagged UInt8 (a.b = 3, b = 1, «a.b» = 2)] Shadow
example : Shadow.tagValue (Shadow.variant Shadow.b) = 1 := rfl
example : Shadow.tagValue (Shadow.variant Shadow.a.b) = 3 := rfl

end Silmaril.CUnion.Diagnostics

-- Only the runtime header is public. There is no other import exposing the tree helpers.
@[expose] public section
namespace Silmaril.CUnion.Examples

@[c_union tagged UInt8 [3, 5]]
inductive Status where
  | code (n : UInt16)
  | detail (n : UInt32)

theorem status_geometry : (treeOf Status).layout = layoutOf Status := HasLayoutTree.layout_eq

end Silmaril.CUnion.Examples
