module

public import Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks
import all Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks

namespace Silmaril.Languages.Starlark.Frontend.Module

private def inLoop (expression : String) : String :=
  "def run():\n  for item in target:\n    value=" ++ expression ++
    "\n    break\n  return value\nout=run()"

public def listPopControls : List MethodControl := [
  ⟨"list-pop-saved-live-default-after-rebinding", setup ++
    "def run():\n  current=alias\n  saved=note(1,current).pop\n  current=[53]\n" ++
    "  alias.append(31)\n  return saved()*100+current[0]\nout=run()",
    .ok 3153, [7], 1⟩,
  ⟨"list-pop-negative-and-first-with-spreads", setup ++
    "alias.extend([8,9])\na=note(1,alias).pop(*[note(2,-2)], **{})\n" ++
    "b=alias.pop(-2)\nout=a*100+b*10+target[0]",
    .ok 879, [9], 12⟩,
  ⟨"list-pop-index-operand-mutates-reached-list", setup ++
    "def index():\n  alias.append(31)\n  return note(2,1)\nout=note(1,alias).pop(index())",
    .ok 31, [7], 12⟩,
  ⟨"list-pop-shares-removed-reference", setup ++
    "child=[9]\nother=[child,7]\nitem=other.pop(0)\nitem[0]=41\nout=child[0]+len(other)",
    .ok 42, [7], 0⟩,
  ⟨"list-pop-and-dictionary-pop-dispatch", setup ++
    "table={7:31}\nout=note(1,alias).pop()+note(2,table).pop(7,90)+len(table)",
    .ok 38, [], 12⟩,
  ⟨"list-pop-error-keeps-reached-list-edit", setup ++
    "def index():\n  alias.append(31)\n  return note(2,2)\nout=note(1,alias).pop(index())",
    .error (.popBounds 2 2), [7,31], 12⟩,
  ⟨"list-pop-empty-default", setup ++ "alias.clear()\nout=note(1,alias).pop()",
    .error (.popBounds (-1) 0), [], 1⟩,
  ⟨"list-pop-bool-index", setup ++ "alias.append(31)\nout=alias.pop(note(1,True))",
    .error (.methodIndexType .pop (.scalar (.bool true))), [7,31], 1⟩,
  ⟨"list-pop-float-index", setup ++ "out=alias.pop(note(1,0.0))",
    .error (.methodIndexType .pop (.scalar (.float 0))), [7], 1⟩,
  ⟨"list-pop-largest-int64-uses-list-bounds", setup ++ "out=alias.pop(note(1,9223372036854775807))",
    .error (.popBounds 9223372036854775807 1), [7], 1⟩,
  ⟨"list-pop-smallest-int64-uses-list-bounds", setup ++ "out=alias.pop(note(1,-9223372036854775808))",
    .error (.popBounds (-9223372036854775808) 1), [7], 1⟩,
  ⟨"list-pop-above-int64", setup ++ "out=alias.pop(note(1,9223372036854775808))",
    .error (.methodIndexOverflow .pop 9223372036854775808), [7], 1⟩,
  ⟨"list-pop-below-int64", setup ++ "out=alias.pop(note(1,-9223372036854775809))",
    .error (.methodIndexOverflow .pop (-9223372036854775809)), [7], 1⟩,
  ⟨"list-pop-active-valid-index", setup ++ inLoop "note(1,alias).pop(-1)",
    .error (.iterating .pop), [7], 1⟩,
  ⟨"list-pop-bounds-before-active-guard", setup ++ inLoop "alias.pop(note(1,-2))",
    .error (.popBounds (-2) 1), [7], 1⟩,
  ⟨"list-pop-type-before-active-guard", setup ++ inLoop "alias.pop(note(1,0.0))",
    .error (.methodIndexType .pop (.scalar (.float 0))), [7], 1⟩,
  ⟨"list-pop-keywords-before-arity-and-guard", setup ++
    inLoop "alias.pop(note(1,[]),note(2,0),x=note(3,9))", .error (.keyword .pop), [7], 123⟩,
  ⟨"list-pop-arity-before-index", setup ++ "out=note(1,alias).pop(note(2,[]),note(3,0))",
    .error (.arity .pop 2), [7], 123⟩,
  ⟨"list-pop-operand-error-before-dispatch", setup ++ "out=note(1,alias).pop(len(note(2,9)),note(3,0))",
    .error .argument, [7], 12⟩]

#guard listPopControls.all runControl

public def frozenListPopControls : List FrozenMethodControl := [
  ⟨"list-pop-frozen-method-only-export", .pop, frozenSetup ++ "out=note(1,saved)()", none, false⟩,
  ⟨"list-pop-bounds-before-frozen-guard", .pop, frozenSetup ++ "out=saved(note(1,1))",
    some (.popBounds 1 1), false⟩,
  ⟨"list-pop-type-before-frozen-guard-keeps-allocation", .pop, frozenSetup ++ "out=saved(note(1,[9]))",
    some (.methodIndexType .pop (.list 0)), true⟩,
  ⟨"list-pop-overflow-before-frozen-guard", .pop, frozenSetup ++ "out=saved(note(1,9223372036854775808))",
    some (.methodIndexOverflow .pop 9223372036854775808), false⟩]

#guard frozenListPopControls.all frozenReached

public def listPopSimpleSource := "xs=[7]\nout=xs.pop()"

#guard match runUtf8 listPopSimpleSource.toUTF8 with
  | .ok (.ok published state) =>
    published.exports.lookup "out" == some (int 7) &&
      ((published.exports.lookup "xs").bind fun value => value.address? >>= fun address => state.heap[address]?) ==
        some ⟨.list [], true⟩
  | _ => false

-- Returning a reference, including a reference to the receiver itself,
-- leaves all other cells and the heap size unchanged.
#guard Id.run do
  let child : Lists.Cell := ⟨.list [int 19], false⟩
  let before : Lists.State :=
    { heap := #[⟨.list [.list 1, .list 0, int 7], false⟩, child], iterators := [1] }
  let .ok (.list 0) final :=
    Functions.Builtins.invoke (.listPop 0) ⟨[int (-2)], []⟩ before | return false
  return final.heap == #[⟨.list [.list 1, int 7], false⟩, child] && final.iterators == before.iterators

#guard
  let before : Lists.State := { heap := #[⟨.list [], true⟩], iterators := [0] }
  let full := { before with heap := #[⟨.list [int 7], true⟩] }
  match Functions.Builtins.invoke (.listPop 0) ⟨[], []⟩ before,
      Functions.Builtins.invoke (.listPop 0) ⟨[int 0], []⟩ full with
  | .error (.indexRange (-1) 0) empty, .error (.frozen 0) guarded =>
    empty.heap == before.heap && guarded.heap == full.heap &&
      empty.iterators == before.iterators && guarded.iterators == full.iterators
  | _, _ => false

#guard
  let select := "a=[7].pop\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin (.listPop left)) (.builtin (.listPop right))),
      some (.unhashableKey (.tuple _)) => left == right
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module
