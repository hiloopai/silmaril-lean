module

public import Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks
import all Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks

namespace Silmaril.Languages.Starlark.Frontend.Module

public def stringSearchControls : List MethodControl := [
  ⟨"string-search-first-last-overlap", setup ++
    "out='ababa'.find('aba')*1000+'ababa'.rfind('aba')*100+'ababa'.index('aba')*10+'ababa'.rindex('aba')",
    .ok 202, [7], 0⟩,
  ⟨"string-search-absolute-window-offsets", setup ++
    "out='bonbon'.find('on',2)*10+'bonbon'.rindex('on',None,5)", .ok 41, [7], 0⟩,
  ⟨"string-search-shared-utf8-hit", setup ++
    "out='雪é🙂'.find('雪é')*10+'雪é🙂'.rindex('雪é')", .ok 0, [7], 0⟩,
  ⟨"string-search-utf8-offsets", setup ++
    "out='é雪xé雪x'.find('x')*10+'é雪xé雪x'.rfind('x')", .ok 61, [7], 0⟩,
  ⟨"string-search-split-start", setup ++ "out='éx'.index(note(1,'x'),1,3)", .ok 2, [7], 1⟩,
  ⟨"string-search-split-end", setup ++ "out='xé'.rfind(note(1,'é'),0,2)", .ok (-1), [7], 1⟩,
  ⟨"string-search-saved-receivers-and-spreads", setup ++
    "def run():\n  current='bonbon'\n  a=note(1,current).find\n  b=note(2,current).rfind\n" ++
    "  c=note(3,current).index\n  d=note(4,current).rindex\n  current='off'\n" ++
    "  return a(*[note(5,'on'),2], **{})*1000+b('on')*100+c('on')*10+d('on')\nout=run()",
    .ok 4414, [7], 12345⟩,
  ⟨"string-search-negative-bounds", setup ++
    "out='bonbon'.index('on',-5,-1)*10+'bonbon'.rfind('on',-4,-1)", .ok 9, [7], 0⟩,
  ⟨"string-search-int32-extremes", setup ++ "out='abc'.rindex('b',-2147483648,2147483647)",
    .ok 1, [7], 0⟩,
  ⟨"string-search-empty-needle-endpoints", setup ++
    "out='abcde'.find('',1,4)*100+'abcde'.rindex('',1,4)*10+'abcde'.rfind('',4,4)",
    .ok 144, [7], 0⟩,
  ⟨"string-search-empty-receiver", setup ++ "out=''.index('')*10+''.rfind('')", .ok 0, [7], 0⟩,
  ⟨"string-search-empty-needle-past-end", setup ++ "out='abc'.find('',4)", .ok 3, [7], 0⟩,
  ⟨"string-search-empty-needle-reversed", setup ++ "out='abc'.rindex('',2,1)", .ok 2, [7], 0⟩,
  ⟨"string-search-absent-and-overlong", setup ++
    "out='bonbon'.find('on',2,5)*100+'abc'.rfind('a',2,1)*10+'a'.find('ab')", .ok (-111), [7], 0⟩,
  ⟨"string-search-index-miss", setup ++ "out=note(1,'abc').index(note(2,'x'),note(3,0))",
    .error (.missingSubstring .index), [7], 123⟩,
  ⟨"string-search-rindex-miss-retains-edit", setup ++
    "def end():\n  alias.append(31)\n  return note(4,1)\n" ++
    "out=note(1,'abc').rindex(note(2,'c'),note(3,0),end())",
    .error (.missingSubstring .rindex), [7,31], 1234⟩,
  ⟨"string-search-needle-before-bounds", setup ++
    "out=note(1,'abc').find(note(2,('a','b')),note(3,0.0),note(4,2147483648))",
    .error (.stringNeedleType .find (.tuple 0)), [7], 1234⟩,
  ⟨"string-search-start-before-end", setup ++
    "out='abc'.rfind(note(1,''),note(2,0.0),note(3,2147483648))",
    .error (.stringBoundType .rfind true (.scalar (.float 0))), [7], 123⟩,
  ⟨"string-search-end-before-empty-needle-match", setup ++
    "out='abc'.index(note(1,''),note(2,None),note(3,0.0))",
    .error (.stringBoundType .index false (.scalar (.float 0))), [7], 123⟩,
  ⟨"string-search-overflow-before-miss", setup ++ "out='abc'.rfind('x',0,note(1,2147483648))",
    .error (.stringBoundOverflow .rfind false 2147483648), [7], 1⟩,
  ⟨"string-search-negative-overflow", setup ++ "out='abc'.rindex('a',note(1,-2147483649))",
    .error (.stringBoundOverflow .rindex true (-2147483649)), [7], 1⟩,
  ⟨"string-search-bool-bound", setup ++ "out='abc'.find('b',note(1,True))",
    .error (.stringBoundType .find true (.scalar (.bool true))), [7], 1⟩,
  ⟨"string-search-missing-argument", setup ++ "out=note(1,'abc').find()",
    .error (.arity .find 0), [7], 1⟩,
  ⟨"string-search-extra-before-type-checks", setup ++ "out='abc'.rindex(note(1,7),note(2,0),note(3,3),note(4,4))",
    .error (.arity .rindex 4), [7], 1234⟩,
  ⟨"string-search-keywords-before-arity", setup ++ "out='abc'.index(1,2,3,note(1,4),x=note(2,5))",
    .error (.keyword .index), [7], 12⟩,
  ⟨"string-search-operand-error-before-dispatch", setup ++
    "out=note(1,'abc').rfind(note(2,7),len(note(3,9)),note(4,0))",
    .error .argument, [7], 123⟩]

#guard stringSearchControls.all runControl

public def stringCountControls : List MethodControl := [
  ⟨"string-count-nonoverlap-and-adjacent", setup ++
    "out='ababa'.count('aba')*100+'aaaaa'.count('aa')*10+'ab!abab'.count('ab')", .ok 123, [7], 0⟩,
  ⟨"string-count-nonoverlap-utf8", setup ++ "out='🙂🙂🙂'.count('🙂🙂')", .ok 1, [7], 0⟩,
  ⟨"string-count-negative-bounds", setup ++ "out='aabaa'.count('aa',-4,-1)", .ok 0, [7], 0⟩,
  ⟨"string-count-admitted-int32-extremes", setup ++ "out='ababa'.count('ab',-2147483648,2147483647)",
    .ok 2, [7], 0⟩,
  ⟨"string-count-saved-receiver-and-spreads", setup ++
    "def run():\n  current='aéaé'\n  saved=note(1,current).count\n  current='x'\n" ++
    "  return saved(*[note(2,'aé'),note(3,None)], **{})\nout=run()", .ok 2, [7], 123⟩,
  ⟨"string-count-empty-needle-runes", setup ++ "out='aé雪🙂�'.count('',None,None)", .ok 6, [7], 0⟩,
  ⟨"string-count-empty-receiver", setup ++ "out=''.count('')*10+''.count('x')", .ok 10, [7], 0⟩,
  ⟨"string-count-empty-window", setup ++ "out='abc'.count('',2,2)*10+'abc'.count('a',2,2)", .ok 10, [7], 0⟩,
  ⟨"string-count-miss-and-too-long", setup ++ "out='abc'.count('abcd')+'abc'.count('x',1)", .ok 0, [7], 0⟩,
  ⟨"string-count-empty-needle-reversed", setup ++ "out='abc'.count('',2,1)", .ok 1, [7], 0⟩,
  ⟨"string-count-empty-needle-past-end", setup ++ "out='abc'.count('',4)", .ok 1, [7], 0⟩,
  ⟨"string-count-empty-needle-split-start", setup ++ "out='🙂x'.count(note(1,''),1,4)", .ok 4, [7], 1⟩,
  ⟨"string-count-empty-needle-split-end", setup ++ "out='🙂x'.count(note(1,''),0,3)", .ok 4, [7], 1⟩,
  ⟨"string-count-empty-needle-both-edges", setup ++ "out='🙂é🙂'.count('',2,8)", .ok 6, [7], 0⟩,
  ⟨"string-count-nonempty-split-end", setup ++ "out='aé'.count('é',0,2)", .ok 0, [7], 0⟩,
  ⟨"string-count-bool-bound", setup ++ "out='abc'.count('b',note(1,True))",
    .error (.stringBoundType .count true (.scalar (.bool true))), [7], 1⟩,
  ⟨"string-count-wide-bound-before-miss", setup ++ "out='abc'.count('abcabc',0,note(1,2147483648))",
    .error (.stringBoundOverflow .count false 2147483648), [7], 1⟩,
  ⟨"string-count-needle-before-bounds", setup ++
    "out=note(1,'abc').count(note(2,('a','b')),note(3,0.0),note(4,2147483648))",
    .error (.stringNeedleType .count (.tuple 0)), [7], 1234⟩,
  ⟨"string-count-start-before-end", setup ++ "out='abc'.count(note(1,''),note(2,0.0),note(3,2147483648))",
    .error (.stringBoundType .count true (.scalar (.float 0))), [7], 123⟩,
  ⟨"string-count-end-error-retains-edit", setup ++
    "def end():\n  alias.append(31)\n  return note(4,0.0)\nout=note(1,'').count(note(2,''),note(3,None),end())",
    .error (.stringBoundType .count false (.scalar (.float 0))), [7,31], 1234⟩,
  ⟨"string-count-missing-argument", setup ++ "out=note(1,'abc').count()",
    .error (.arity .count 0), [7], 1⟩,
  ⟨"string-count-extra-before-type-checks", setup ++ "out='abc'.count(note(1,7),note(2,0),note(3,3),note(4,4))",
    .error (.arity .count 4), [7], 1234⟩,
  ⟨"string-count-keyword-before-arity", setup ++ "out='abc'.count(1,2,3,note(1,4),x=note(2,5))",
    .error (.keyword .count), [7], 12⟩,
  ⟨"string-count-operand-error-before-dispatch", setup ++
    "out=note(1,'abc').count(note(2,7),len(note(3,9)),note(4,0))",
    .error .argument, [7], 123⟩]

#guard stringCountControls.all runControl

-- Adding a bound method leaves language equality and key admission restricted.
#guard ([.find, .rfind, .index, .rindex, .count] : List Lists.StringSearch).all fun kind =>
  let select := s!"a='abc'.{kind.name}\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin (.stringSearch left a)) (.builtin (.stringSearch right b))),
      some (.unhashableKey (.tuple _)) => left == kind && right == kind && a == b
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module
