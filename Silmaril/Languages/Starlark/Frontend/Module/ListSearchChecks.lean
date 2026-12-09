module

public import Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks
import all Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks
import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

private def inLoop (statement result : String) : String :=
  "def run():\n  for item in target:\n    " ++ statement ++
    "\n    break\n  return " ++ result ++ "\nout=run()"

private def cycle := "cycle=[]\ncycle.append(cycle)\nother=[cycle,9]\n"

public def listSearchControls : List MethodControl := [
  ⟨"list-remove-saved-live-receiver-and-spreads", setup ++
    "alias.extend([8,7])\ndef needle():\n  alias[0]=31\n  return note(2,7)\n" ++
    "def run():\n  current=alias\n  saved=note(1,current).remove\n  current=[53]\n" ++
    "  result=saved(*[needle()], **{})\n  return target[0]*100+current[0] if result==None else 0\nout=run()",
    .ok 3153, [31,8], 12⟩,
  ⟨"list-remove-first-mixed-numeric-match", setup ++
    "other=[(7,),2,(7.0,)]\nresult=other.remove((7.0,))\n" ++
    "out=41 if result==None and other[0]==2 and type(other[1][0])==type(0.0) else 0",
    .ok 41, [7], 0⟩,
  ⟨"list-remove-keeps-survivor-references", setup ++
    "a=[9]\nb=[8]\nc=[9]\nother=[a,b,c]\nother.remove([9])\nother[1][0]=41\nout=c[0]+a[0]",
    .ok 50, [7], 0⟩,
  ⟨"list-remove-missing-after-operand-edit", setup ++
    "def needle():\n  alias.append(8)\n  return note(2,31)\nout=note(1,alias).remove(needle())",
    .error (.missingListValue .remove (int 31)), [7,8], 12⟩,
  ⟨"list-remove-match-skips-unsupported-tail", setup ++
    "other=[7,range(1)]\nother.remove(7)\nout=len(other)",
    .ok 1, [7], 0⟩,
  ⟨"list-remove-pinned-depth-on-identity", setup ++ cycle ++ "out=other.remove(note(1,cycle))",
    .error .searchDepth, [7], 1⟩,
  ⟨"list-remove-active-guard", setup ++ inLoop "note(1,alias).remove(note(2,7))" "len(target)",
    .error (.iterating .remove), [7], 12⟩,
  ⟨"list-remove-guard-before-comparison", setup ++ inLoop "alias.remove(note(1,range(1)))" "len(target)",
    .error (.iterating .remove), [7], 1⟩,
  ⟨"list-remove-missing-argument", setup ++ "out=note(1,alias).remove()",
    .error (.arity .remove 0), [7], 1⟩,
  ⟨"list-remove-keywords-before-arity-and-guard", setup ++
    inLoop "alias.remove(note(1,7),note(2,31),x=note(3,9))" "len(target)",
    .error (.keyword .remove), [7], 123⟩,
  ⟨"list-index-saved-live-window-and-spreads", setup ++
    "alias.extend([2,7,7])\ndef run():\n  current=alias\n  saved=note(1,current).index\n  current=[]\n" ++
    "  return saved(*[note(2,7),note(3,-2),note(4,-1)], **{})\nout=run()",
    .ok 2, [7,2,7,7], 1234⟩,
  ⟨"list-index-first-from-start", setup ++
    "alias.extend([2,7,7])\nout=alias.index(note(1,7),note(2,1))",
    .ok 2, [7,2,7,7], 12⟩,
  ⟨"list-index-bound-operands-update-length", setup ++
    "def end():\n  alias.append(31)\n  return note(3,-1)\n" ++
    "out=note(1,alias).index(note(2,7),-2,end())",
    .ok 0, [7,31], 123⟩,
  ⟨"list-index-none-bounds", setup ++ "out=alias.index(note(1,7),note(2,None),note(3,None))",
    .ok 0, [7], 123⟩,
  ⟨"list-index-exclusive-window-skips-unsupported-fields", setup ++
    "other=[range(2),7,range(3)]\nout=other.index(7,1,2)",
    .ok 1, [7], 0⟩,
  ⟨"list-index-mixed-numeric-tuple-match", setup ++
    "other=[(6,), (7,), (7.0,)]\nout=other.index((7.0,))",
    .ok 1, [7], 0⟩,
  ⟨"list-index-bool-is-distinct-from-int", setup ++ "other=[True,1]\nout=other.index(note(1,1))",
    .ok 1, [7], 1⟩,
  ⟨"list-index-reversed-window-is-empty", setup ++ "out=alias.index(note(1,7),note(2,1),note(3,0))",
    .error (.missingListValue .index (int 7)), [7], 123⟩,
  ⟨"list-index-start-type-before-end", setup ++ "out=alias.index(note(1,7),note(2,False),note(3,0.0))",
    .error (.indexBoundType true (.scalar (.bool false))), [7], 123⟩,
  ⟨"list-index-validates-end-even-with-empty-start", setup ++
    "out=alias.index(note(1,7),note(2,1),note(3,0.0))",
    .error (.indexBoundType false (.scalar (.float 0))), [7], 123⟩,
  ⟨"list-index-int32-endpoints-clip", setup ++ "out=alias.index(note(1,7),-2147483648,2147483647)",
    .ok 0, [7], 1⟩,
  ⟨"list-index-end-above-int32", setup ++ "out=alias.index(note(1,7),0,2147483648)",
    .error (.indexBoundOverflow false 2147483648), [7], 1⟩,
  ⟨"list-index-start-below-int32", setup ++ "out=alias.index(note(1,7),-2147483649)",
    .error (.indexBoundOverflow true (-2147483649)), [7], 1⟩,
  ⟨"list-index-active-read", setup ++ inLoop "found=note(1,alias).index(note(2,7))" "found+41",
    .ok 41, [7], 12⟩,
  ⟨"list-index-pinned-depth-on-identity", setup ++ cycle ++ "out=other.index(note(1,cycle))",
    .error .searchDepth, [7], 1⟩,
  ⟨"list-index-missing-argument", setup ++ "out=note(1,alias).index()",
    .error (.arity .index 0), [7], 1⟩,
  ⟨"list-index-extra-arguments-before-bounds", setup ++ "out=alias.index(note(1,7),note(2,0.0),note(3,0),note(4,31))",
    .error (.arity .index 4), [7], 1234⟩]

#guard listSearchControls.all runControl

public def frozenListRemoveControls : List FrozenMethodControl := [
  ⟨"list-remove-frozen-before-comparison", .remove, frozenSetup ++ "out=saved(note(1,[9]))", none, true⟩,
  ⟨"list-remove-keywords-before-frozen-guard", .remove, frozenSetup ++ "out=saved(x=note(1,7))",
    some (.keyword .remove), false⟩]

#guard frozenListRemoveControls.all frozenReached

public def frozenListIndexProducer := "def make():\n  return [7,31].index\nsaved=make()"
public def frozenListIndexSource := "load('methods','saved')\nout=saved(31,None,None)"

#guard Id.run do
  let entries : Array Loader.TextEntry :=
    #[⟨frozenListIndexProducer.toUTF8, []⟩, ⟨frozenListIndexSource.toUTF8, [(appendProducerLabel, 0)]⟩]
  let .ok prepared := Loader.prepare entries | return false
  let .ok published final := prepared.load 1 ⟨caller, []⟩ | return false
  let some (.builtin (.listIndex address)) :=
    final.cache.lookup 0 >>= fun provider => provider.exports.lookup "saved" | return false
  return published.exports.lookup "out" == some (int 1) &&
    final.runtime.heap[address]? == some ⟨.list [int 7, int 31], true⟩ &&
    final.cache.map Prod.fst == [1,0] && final.runtime.iterators == caller.iterators

public def rangeListIndexSource := "other=[range(1)]\nout=other.index(range(1))"

-- The Go and CPython range comparison succeeds. The checked comparator
-- still rejects this carrier where the search reaches it.
#guard match runtimeError rangeListIndexSource with
  | some (.comparisonType (.range _) (.range _)) => true
  | _ => false

-- A reached cycle leaves the receiver and all other cells in place.
#guard
  let before : Lists.State := { heap := #[⟨.list [.list 1, int 9], false⟩, ⟨.list [.list 1], false⟩], iterators := [1] }
  match Functions.Builtins.invoke (.listRemove 0) ⟨[.list 1], []⟩ before,
      Functions.Builtins.invoke (.listIndex 0) ⟨[.list 1], []⟩ before with
  | .error .comparisonDepth removed, .error .comparisonDepth indexed =>
    removed.heap == before.heap && indexed.heap == before.heap &&
      removed.iterators == before.iterators && indexed.iterators == before.iterators
  | _, _ => false

#guard ([.remove, .index] : List Lists.Attribute).all fun selector =>
  let select := s!"a=[7].{selector.name}\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin left) (.builtin right)), some (.unhashableKey (.tuple _)) =>
    left == right && left.name == selector.name
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module
