module

public import Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks
import all Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks

namespace Silmaril.Languages.Starlark.Frontend.Module

private def inLoop (statement : String) : String :=
  "def run():\n  for item in target:\n    " ++ statement ++
    "\n    break\n  return len(target)\nout=run()"

public def listInsertControls : List MethodControl := [
  ⟨"list-insert-saved-live-receiver-and-spreads", setup ++
    "alias.extend([8,9])\ndef run():\n  current=alias\n  saved=note(1,current).insert\n" ++
    "  current=[4]\n  result=saved(*[note(2,-1),note(3,31)], **{})\n" ++
    "  return target[2]*100+current[0] if result==None else 0\nout=run()",
    .ok 3104, [7,8,31,9], 123⟩,
  ⟨"list-insert-argument-effects-before-clipping", setup ++
    "def payload():\n  alias.append(31)\n  return note(3,9)\n" ++
    "result=note(1,alias).insert(note(2,-1),payload())\nout=target[1] if result==None else 0",
    .ok 9, [7,9,31], 123⟩,
  ⟨"list-insert-exact-end-and-negative-boundaries", setup ++
    "alias.append(8)\nalias.insert(2,9)\nalias.insert(-3,31)\nalias.insert(-9,41)\n" ++
    "out=target[0]*10+len(target)",
    .ok 415, [41,31,7,8,9], 0⟩,
  ⟨"list-insert-int64-extremes-clip", setup ++
    "alias.insert(note(1,9223372036854775807),note(2,31))\n" ++
    "alias.insert(note(3,-9223372036854775808),note(4,41))\nout=target[0]*10+target[2]",
    .ok 441, [41,7,31], 1234⟩,
  ⟨"list-insert-into-empty-list", setup ++
    "alias.clear()\nresult=alias.insert(9223372036854775807,31)\nout=target[0] if result==None else 0",
    .ok 31, [31], 0⟩,
  ⟨"list-insert-preserves-both-child-references", setup ++
    "old=[9]\nchild=[12]\nother=[old]\nresult=other.insert(0,child)\n" ++
    "other[0][0]=31\nother[1][0]=41\nout=child[0]+old[0] if result==None else 0",
    .ok 72, [7], 0⟩,
  ⟨"list-insert-above-int64-keeps-reached-edit", setup ++
    "def payload():\n  alias.append(31)\n  return note(3,9)\n" ++
    "out=note(1,alias).insert(note(2,9223372036854775808),payload())",
    .error (.methodIndexOverflow .insert 9223372036854775808), [7,31], 123⟩,
  ⟨"list-insert-below-int64", setup ++
    "out=alias.insert(note(1,-9223372036854775809),note(2,31))",
    .error (.methodIndexOverflow .insert (-9223372036854775809)), [7], 12⟩,
  ⟨"list-insert-bool-index", setup ++ "out=alias.insert(note(1,True),note(2,31))",
    .error (.methodIndexType .insert (.scalar (.bool true))), [7], 12⟩,
  ⟨"list-insert-float-index", setup ++ "out=alias.insert(note(1,0.0),note(2,31))",
    .error (.methodIndexType .insert (.scalar (.float 0))), [7], 12⟩,
  ⟨"list-insert-no-default-arguments", setup ++ "out=note(1,alias).insert()",
    .error (.arity .insert 0), [7], 1⟩,
  ⟨"list-insert-one-argument-arity-before-index", setup ++ "out=note(1,alias).insert(note(2,[]))",
    .error (.arity .insert 1), [7], 12⟩,
  ⟨"list-insert-extra-argument-effects", setup ++ "out=alias.insert(note(1,0),note(2,31),note(3,9))",
    .error (.arity .insert 3), [7], 123⟩,
  ⟨"list-insert-index-operand-error-before-value", setup ++
    "out=note(1,alias).insert(len(note(2,9)),note(3,31))", .error .argument, [7], 12⟩,
  ⟨"list-insert-value-operand-error-before-index-conversion", setup ++
    "out=note(1,alias).insert(note(2,[]),len(note(3,9)))", .error .argument, [7], 123⟩,
  ⟨"list-insert-active-guard-before-clipping", setup ++
    inLoop "note(1,alias).insert(9223372036854775807,note(2,31))",
    .error (.iterating .insert), [7], 12⟩,
  ⟨"list-insert-index-type-before-active-guard", setup ++
    inLoop "alias.insert(note(1,0.0),note(2,31))",
    .error (.methodIndexType .insert (.scalar (.float 0))), [7], 12⟩,
  ⟨"list-insert-keywords-before-arity-and-guard", setup ++
    inLoop "alias.insert(note(1,0),x=note(2,31))",
    .error (.keyword .insert), [7], 12⟩]

#guard listInsertControls.all runControl

public def frozenListInsertControls : List FrozenMethodControl := [
  ⟨"list-insert-frozen-keeps-operand-allocation", .insert,
    frozenSetup ++ "out=saved(-9223372036854775808,note(1,[9]))", none, true⟩,
  ⟨"list-insert-type-before-frozen-guard", .insert, frozenSetup ++ "out=saved(None,note(1,31))",
    some (.methodIndexType .insert (.scalar .none)), false⟩,
  ⟨"list-insert-overflow-before-frozen-guard", .insert,
    frozenSetup ++ "out=saved(9223372036854775808,note(1,31))",
    some (.methodIndexOverflow .insert 9223372036854775808), false⟩,
  ⟨"list-insert-arity-before-frozen-guard", .insert, frozenSetup ++ "out=saved(note(1,[9]))",
    some (.arity .insert 1), true⟩]

#guard frozenListInsertControls.all frozenReached

#guard Id.run do
  let child : Lists.Cell := ⟨.list [int 19], false⟩
  let before : Lists.State :=
    { heap := #[⟨.list [.list 1, int 7], false⟩, child], iterators := [1] }
  let .ok (.scalar .none) final :=
    Functions.Builtins.invoke (.listInsert 0) ⟨[int (-1), .list 1], []⟩ before | return false
  return final.heap == #[⟨.list [.list 1, .list 1, int 7], false⟩, child] &&
    final.iterators == before.iterators

#guard
  let before : Lists.State := { heap := #[⟨.list [], true⟩], iterators := [0] }
  match Functions.Builtins.invoke (.listInsert 0) ⟨[int 9223372036854775807, int 31], []⟩ before,
      Functions.Builtins.invoke (.listInsert 0) ⟨[.scalar .none, int 31], []⟩ before with
  | .error (.frozen 0) guarded, .error .indexType invalid =>
    guarded.heap == before.heap && invalid.heap == before.heap &&
      guarded.iterators == before.iterators && invalid.iterators == before.iterators
  | _, _ => false

#guard
  let select := "a=[7].insert\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin (.listInsert left)) (.builtin (.listInsert right))),
      some (.unhashableKey (.tuple _)) => left == right
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module
