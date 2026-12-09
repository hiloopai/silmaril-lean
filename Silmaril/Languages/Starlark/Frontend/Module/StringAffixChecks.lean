module

public import Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks
import all Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks

namespace Silmaril.Languages.Starlark.Frontend.Module

public def stringAffixControls : List MethodControl := [
  ⟨"string-affix-direct-utf8", setup ++
    "out=7 if '雪é🙂'.startswith('雪é') and '雪é🙂'.endswith('é🙂') else 0", .ok 7, [7], 0⟩,
  ⟨"string-affix-ascii-windows", setup ++
    "out=7 if 'abcde'.startswith('bc',1,3) and 'abcde'.endswith('cd',0,4) else 0", .ok 7, [7], 0⟩,
  ⟨"string-affix-saved-receiver-and-spreads", setup ++
    "def run():\n  current='snow-é'\n  saved=note(1,current).endswith\n  current='x'\n" ++
    "  good=saved(*[note(2,('x','é')),note(3,None)], **{})\n" ++
    "  return 7 if good and current=='x' else 0\nout=run()", .ok 7, [7], 123⟩,
  ⟨"string-affix-match-skips-bad-tuple-tail", setup ++
    "out=7 if 'abc'.startswith(('ab',31)) and 'abc'.endswith(('bc',())) else 0", .ok 7, [7], 0⟩,
  ⟨"string-affix-tuple-misses-and-empty-tuple", setup ++
    "out=0 if 'abc'.endswith(('ab','z')) or 'abc'.startswith(()) else 7", .ok 7, [7], 0⟩,
  ⟨"string-affix-empty-receiver", setup ++
    "out=7 if ''.startswith('') and ''.endswith(('a','')) else 0", .ok 7, [7], 0⟩,
  ⟨"string-affix-int32-extremes-and-none", setup ++
    "out=7 if 'é'.startswith('é',-2147483648,2147483647) and 'é'.endswith('é',None,None) else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-affix-negative-bounds", setup ++
    "out=7 if 'abc'.endswith('b',-3,-1) and 'abc'.startswith('b',-2,-1) else 0", .ok 7, [7], 0⟩,
  ⟨"string-affix-utf8-byte-start", setup ++ "out=7 if 'éx'.startswith(note(1,'x'),2) else 0",
    .ok 7, [7], 1⟩,
  ⟨"string-affix-utf8-split-suffix", setup ++ "out=7 if 'xé'.endswith(note(1,'é'),0,2) else 0",
    .ok 0, [7], 1⟩,
  ⟨"string-affix-utf8-split-still-matches-prefix", setup ++ "out=7 if 'aé'.startswith('a',0,2) else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-affix-empty-start-beyond-end", setup ++ "out=7 if 'abc'.startswith('',4) else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-affix-empty-reversed-window", setup ++ "out=7 if 'abc'.endswith('',2,1) else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-affix-end-above-int32", setup ++ "out=7 if 'abc'.endswith(note(1,'c'),0,note(2,2147483648)) else 0",
    .error (.affixBoundOverflow false 2147483648), [7], 12⟩,
  ⟨"string-affix-start-below-int32", setup ++ "out=7 if 'abc'.startswith(note(1,'a'),-2147483649) else 0",
    .error (.affixBoundOverflow true (-2147483649)), [7], 1⟩,
  ⟨"string-affix-bool-bound", setup ++ "out=7 if 'abc'.startswith(note(1,'b'),note(2,True)) else 0",
    .error (.affixBoundType true (.scalar (.bool true))), [7], 12⟩,
  ⟨"string-affix-bad-tuple-field-before-match", setup ++
    "out=note(1,'abc').endswith(note(2,('z',31,'c')),note(3,0),note(4,3))",
    .error (.affixElementType .suffix 1 (int 31)), [7], 1234⟩,
  ⟨"string-affix-nested-tuple-field-rejected", setup ++ "out='abc'.startswith(note(1,('z',('a',))))",
    .error (.affixElementType .prefix 1 (.tuple 0)), [7], 1⟩,
  ⟨"string-affix-list-pattern-rejected", setup ++ "out='abc'.startswith(note(1,['a']))",
    .error (.affixPatternType .prefix (.list 0)), [7], 1⟩,
  ⟨"string-affix-start-error-before-end-and-pattern", setup ++
    "out=note(1,'abc').endswith(note(2,31),note(3,0.0),note(4,False))",
    .error (.affixBoundType true (.scalar (.float 0))), [7], 1234⟩,
  ⟨"string-affix-end-error-keeps-reached-edit", setup ++
    "def stop():\n  alias.append(31)\n  return note(4,0.0)\n" ++
    "out=note(1,'abc').startswith(note(2,31),note(3,3),stop())",
    .error (.affixBoundType false (.scalar (.float 0))), [7,31], 1234⟩,
  ⟨"string-affix-no-pattern", setup ++ "out=note(1,'abc').endswith()",
    .error (.arity (.affix .suffix) 0), [7], 1⟩,
  ⟨"string-affix-extra-arguments-before-bounds", setup ++
    "out='abc'.startswith(note(1,'a'),note(2,0.0),note(3,3),note(4,9))",
    .error (.arity (.affix .prefix) 4), [7], 1234⟩,
  ⟨"string-affix-keywords-before-arity", setup ++
    "out='abc'.endswith(note(1,31),note(2,0.0),note(3,3),note(4,9),x=note(5,7))",
    .error (.keyword (.affix .suffix)), [7], 12345⟩,
  ⟨"string-affix-operand-error-before-dispatch", setup ++
    "out=note(1,'abc').startswith(note(2,31),len(note(3,9)),note(4,9))",
    .error .argument, [7], 123⟩]

#guard stringAffixControls.all runControl

-- No result or tuple read allocates a cell. Even a malformed tuple receiver
-- preserves the reached store once dispatch returns its exact error.
#guard Id.run do
  let before : Lists.State :=
    { heap := #[⟨.tuple [.string "a", int 31] none, false⟩, ⟨.list [int 7], false⟩], iterators := [1] }
  let builtin := Lists.Builtin.stringAffix .prefix "abc"
  let .ok (.scalar (.bool true)) success := Functions.Builtins.invoke builtin ⟨[.tuple 0], []⟩ before | return false
  let .error (.danglingAddress 2) failure := Functions.Builtins.invoke builtin ⟨[.tuple 2], []⟩ before | return false
  return success.heap == before.heap && failure.heap == before.heap &&
    success.iterators == before.iterators && failure.iterators == before.iterators

#guard ([.prefix, .suffix] : List Lists.StringAffix).all fun kind =>
  let select := s!"a='abc'.{kind.name}\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin (.stringAffix left a)) (.builtin (.stringAffix right b))),
      some (.unhashableKey (.tuple _)) => left == kind && right == kind && a == b
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module
