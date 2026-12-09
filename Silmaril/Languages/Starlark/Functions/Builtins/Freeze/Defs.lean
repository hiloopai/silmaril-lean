module

public import Silmaril.Languages.Starlark.Functions.Arguments.Defs
public import Silmaril.Languages.Starlark.Lists.Freeze.Defs

/-! # Explicit `_freeze`: the one-root checked host operation

Uses the same reachability engine as module publication, but respects the
entry heap's frozen mutable barriers and never visits other module roots.
Only the existing heap addresses are used; the original value is returned.
-/

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Freeze

open Lists

/-- Go rejects all keywords before checking the number of positionals. -/
def unpack (actual : Actual) : Except Error Lists.Value :=
  match actual.keywords, actual.positional with
  | _ :: _, _ => .error .freezeKeywords
  | [], [value] => .ok value
  | [], values => .error (.builtinArity (.host .freeze) 1 1 values.length)

/-- Conservative limits for the current finite saturation algorithm. These
are host-entry checks, not constraints on publication or scalar identities. -/
def heapLimit : Nat := 128
def fieldLimit : Nat := 1024

/-- Count fields even if they do not contain addresses. This bounds graph-edge
inspection without copying any payload, elements or closures. -/
def fieldCount : Contents → Nat
  | .list values | .tuple values _ | .set values => values.length
  | .dict entries => 2 * entries.length
  | .binding _ => 1
  | .moduleObj _ members | .hostObject _ members => members.length
  | .function fn => fn.captures.length + fn.defaults.length
  | .boundSearch .. => 0

def admit (heap : Heap) (root : Address) : Except Error Unit := do
  if heap[root]?.isNone then throw (.danglingAddress root)
  if heap.size > heapLimit then throw (.freezeHeapLimit heap.size)
  let fields := heap.foldl (fun n cell => n + fieldCount cell.contents) 0
  if fields > fieldLimit then throw (.freezeFieldLimit fields)

/-- A root without a heap edge is genuinely immutable. A bound mutable method
has its receiver address as root; tuple/function roots are not inert. -/
def valueAt (value : Lists.Value) : Meaning Lists.Value := fun state =>
  match value.address? with
  | none => .ok value state
  | some root =>
    match admit state.heap root with
    | .error err => .error err state
    | .ok () => .ok value (state.freeze [value] .explicit)

def call (actual : Actual) : Meaning Lists.Value := fun state =>
  match unpack actual with
  | .error err => .error err state
  | .ok value => valueAt value state

end Silmaril.Languages.Starlark.Functions.Builtins.Freeze
