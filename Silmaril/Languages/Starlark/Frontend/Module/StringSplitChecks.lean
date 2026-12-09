module

public import Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks
import all Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks

namespace Silmaril.Languages.Starlark.Frontend.Module

private def freshSource := setup ++
  "def sep():\n  alias.append(31)\n  return note(2,'🙂')\n" ++
  "a=note(1,'é🙂雪').split(sep())\nb='é🙂雪'.split('🙂')\na[0]='changed'\n" ++
  "out=7 if a==['changed','雪'] and b==['é','雪'] else 0"

public def stringSplitControls : List MethodControl := [
  ⟨"string-split-explicit-empty-fields", setup ++
    "out=7 if ',a,,b,'.split(',')==['','a','','b',''] and ',a,,b,'.rsplit(',')==['','a','','b',''] else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-split-empty-receiver", setup ++
    "out=7 if ''.split('🙂')==[''] and ''.rsplit('🙂',1)==[''] and ''.split()==[] and ''.rsplit(None,0)==[] else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-split-explicit-direction-and-remainder", setup ++
    "out=7 if 'a,,b,'.split(',',2)==['a','','b,'] and 'a,,b,'.rsplit(',',2)==['a,','b',''] else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-split-explicit-zero-and-negative", setup ++
    "out=7 if ',a,'.split(',',0)==[',a,'] and ',a,'.rsplit(',',0)==[',a,'] and ',a,'.split(',',-7)==['','a',''] else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-split-right-overlap-policy", setup ++
    "out=7 if 'aaa'.rsplit('aa',1)==['','a'] and 'ééé'.rsplit('éé',-7)==['','é'] else 3",
    .ok 7, [7], 0⟩,
  ⟨"string-split-explicit-utf8-boundaries", setup ++
    "out=7 if 'é🙂雪🙂終'.split('🙂',1)==['é','雪🙂終'] and 'é🙂雪🙂終'.rsplit('🙂',1)==['é🙂雪','終'] else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-split-whitespace-default-and-none", setup ++
    "out=7 if '  é 雪 🙂　 '.split()==['é','雪','🙂'] and '  é 雪 🙂　 '.rsplit(None)==['é','雪','🙂'] else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-split-whitespace-limited-remainders", setup ++
    "out=7 if '  a b\t c  '.split(None,1)==['a','b\t c  '] and '  a b\t c  '.rsplit(None,1)==['  a b','c'] else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-split-whitespace-zero", setup ++
    "out=7 if '  a  b  '.split(None,0)==['a  b  '] and '  a  b  '.rsplit(None,0)==['  a  b'] and " ++
    "'  '.split(None,0)==[] else 0", .ok 7, [7], 0⟩,
  ⟨"string-split-whitespace-exact-limit-retains-outer-space", setup ++
    "out=7 if ' a b  '.split(None,1)==['a','b  '] and ' a b  '.rsplit(None,1)==[' a','b'] else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-split-whitespace-negative", setup ++
    "out=7 if '  a b  '.split(None,-99)==['a','b'] and '  a b  '.rsplit(None,-99)==['a','b'] else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-split-whitespace-control-separator", setup ++
    "out=7 if 'a\x1cb'.split()==['a\x1cb'] and 'a\x1cb'.rsplit(None,1)==['a\x1cb'] else 3",
    .ok 7, [7], 0⟩,
  ⟨"string-split-fresh-results-retain-edit", freshSource, .ok 7, [7,31], 12⟩,
  ⟨"string-split-saved-receivers-and-spreads", setup ++
    "def run():\n  current='é🙂雪🙂終'\n  left=note(1,current).split\n  right=note(2,current).rsplit\n" ++
    "  current='x'\n  a=left(*[note(3,'🙂'),note(4,1)], **{})\n  b=right(note(5,'🙂'),note(6,1))\n" ++
    "  return 7 if a==['é','雪🙂終'] and b==['é🙂雪','終'] and current=='x' else 0\nout=run()",
    .ok 7, [7], 123456⟩,
  ⟨"string-split-native-width-explicit", setup ++
    "out=7 if 'a,b'.split(',',9223372036854775807)==['a','b'] and " ++
    "'a,b'.rsplit(',',2147483648)==['a','b'] and ' a b '.split(None,-9223372036854775808)==['a','b'] else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-split-empty-separator-retains-edit", setup ++
    "def sep():\n  alias.append(31)\n  return note(2,'')\nout=note(1,'é').rsplit(sep(),note(3,0))",
    .error .emptySplitSeparator, [7,31], 123⟩,
  ⟨"string-split-count-before-separator", setup ++
    "out=note(1,'é').rsplit(note(2,9),note(3,9223372036854775808))",
    .error (.splitCountOverflow .right 9223372036854775808), [7], 123⟩,
  ⟨"string-split-negative-overflow-before-empty-separator", setup ++ "out='é'.split('',note(1,-9223372036854775809))",
    .error (.splitCountOverflow .left (-9223372036854775809)), [7], 1⟩,
  ⟨"string-split-bool-count", setup ++ "out=7 if 'a b c'.split(None,note(1,True))==['a','b c'] else 0",
    .error (.splitCountType .left (.scalar (.bool true))), [7], 1⟩,
  ⟨"string-split-none-count", setup ++ "out='é'.rsplit(None,note(1,None))",
    .error (.splitCountType .right (.scalar .none)), [7], 1⟩,
  ⟨"string-split-invalid-separator", setup ++ "out='é'.rsplit(note(1,('é',)),0)",
    .error (.splitSeparatorType (.tuple 0)), [7], 1⟩,
  ⟨"string-split-arity-before-validation", setup ++ "out='é'.split(31,note(1,False),note(2,1))",
    .error (.arity (.split .left) 3), [7], 12⟩,
  ⟨"string-split-keywords-before-arity", setup ++ "out='é'.rsplit(31,False,note(1,1),x=note(2,7))",
    .error (.keyword (.split .right)), [7], 12⟩,
  ⟨"string-split-named-separator", setup ++ "out=7 if 'é,雪'.split(sep=note(1,','))==['é','雪'] else 0",
    .error (.keyword (.split .left)), [7], 1⟩,
  ⟨"string-split-operand-error-before-dispatch", setup ++
    "out=note(1,'é').rsplit(note(2,9),len(note(3,9)),note(4,0))", .error .argument, [7], 123⟩]

/-- Delimiter planning exceeds the checked list limit. Go admits the resulting list. -/
public def splitSizeControl : MethodControl :=
  ⟨"string-split-size-error-retains-edit", setup ++
    "def sep():\n  alias.append(31)\n  return note(2,'a')\nout=len(note(1,'a'*65536).split(sep()))",
    .error (.splitSize 65537), [7,31], 12⟩

/-- Go's reverse whitespace preallocation overflows its signed capacity. -/
public def splitCapacityControl : MethodControl :=
  ⟨"string-split-reverse-whitespace-capacity", setup ++
    "out=len(note(1,' a b ').rsplit(note(2,None),note(3,9223372036854775807)))",
    .error .splitCapacityOverflow, [7], 123⟩

#guard stringSplitControls.all runControl && runControl splitSizeControl && runControl splitCapacityControl

#guard Id.run do
  let .ok (.ok published state) := runUtf8 freshSource.toUTF8 | return false
  let some (.list a) := published.exports.lookup "a" | return false
  let some (.list b) := published.exports.lookup "b" | return false
  return b == a + 1 &&
    (state.heap[a]?.map (·.contents)) == some (.list [.string "changed", .string "雪"]) &&
    (state.heap[b]?.map (·.contents)) == some (.list [.string "é", .string "雪"])

#guard ([.left, .right] : List Lists.StringSplit).all fun kind =>
  let select := s!"a='abc'.{kind.name}\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin (.stringSplit first a)) (.builtin (.stringSplit second b))),
      some (.unhashableKey (.tuple _)) => first == kind && second == kind && a == b
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module
