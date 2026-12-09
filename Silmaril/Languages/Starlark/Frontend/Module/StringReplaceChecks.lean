module

public import Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks
import all Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks

namespace Silmaril.Languages.Starlark.Frontend.Module

public def stringReplaceControls : List MethodControl := [
  ⟨"string-replace-nonoverlap", setup ++
    "out=7 if 'ababa'.replace('aba','X')=='Xba' and 'aaaaa'.replace('aa','z')=='zza' else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-replace-deletion-and-no-rescan", setup ++
    "out=7 if 'aababa'.replace('ab','')=='aa' and 'aa'.replace('a','aa',2)=='aaaa' else 0", .ok 7, [7], 0⟩,
  ⟨"string-replace-limits", setup ++
    "out=7 if 'banana'.replace('a','o',0)=='banana' and 'banana'.replace('a','o',2)=='bonona' and " ++
    "'banana'.replace('a','o',-19)=='bonono' else 0", .ok 7, [7], 0⟩,
  ⟨"string-replace-native-width", setup ++
    "out=7 if 'aa'.replace('a','x',2147483648)=='xx' and 'aa'.replace('a','x',-9223372036854775808)=='xx' and " ++
    "'aa'.replace('a','x',9223372036854775807)=='xx' else 0", .ok 7, [7], 0⟩,
  ⟨"string-replace-empty-rune-boundaries", setup ++
    "out=7 if 'é雪🙂'.replace('','|')=='|é|雪|🙂|' and 'é🙂'.replace('','|',2)=='|é|🙂' and " ++
    "'é🙂'.replace('','|',0)=='é🙂' else 0", .ok 7, [7], 0⟩,
  ⟨"string-replace-empty-receiver", setup ++
    "out=7 if ''.replace('','!',100)=='!' and ''.replace('','!',0)=='' and ''.replace('a','!')=='' else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-replace-same-and-missing", setup ++
    "out=7 if '🙂'.replace('','')=='🙂' and 'é'.replace('é','é')=='é' and '😀'.replace('x','é')=='😀' else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-replace-valid-multibyte-matches", setup ++
    "out=7 if 'é🙂é🙂雪'.replace('é🙂','终',1)=='终é🙂雪' and 'é'.replace('é','z')=='é' else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-replace-saved-receiver-and-spreads", setup ++
    "def run():\n  current='é🙂é'\n  saved=note(1,current).replace\n  current='x'\n" ++
    "  result=saved(*[note(2,'é'),note(3,'雪'),note(4,1)], **{})\n" ++
    "  return 7 if result=='雪🙂é' and current=='x' else 0\nout=run()",
    .ok 7, [7], 1234⟩,
  ⟨"string-replace-success-retains-edit", setup ++
    "def new():\n  alias.append(31)\n  return note(3,'雪')\n" ++
    "out=7 if note(1,'éé').replace(note(2,'é'),new(),note(4,1))=='雪é' else 0",
    .ok 7, [7,31], 1234⟩,
  ⟨"string-replace-utf8-result-length", setup ++ "out=len('é🙂'.replace('',note(1,'雪'),2))", .ok 12, [7], 1⟩,
  ⟨"string-replace-exact-size-limit", setup ++ "out=len('a'.replace('', 'x'*65535, 1))", .ok 65536, [7], 0⟩,
  ⟨"string-replace-zero-still-checks-old", setup ++
    "out=note(1,'abc').replace(note(2,9),note(3,True),note(4,0))",
    .error (.replaceArgumentType true (int 9)), [7], 1234⟩,
  ⟨"string-replace-new-type-before-count", setup ++
    "out=note(1,'abc').replace(note(2,'a'),note(3,[]),note(4,9223372036854775808))",
    .error (.replaceArgumentType false (.list 0)), [7], 1234⟩,
  ⟨"string-replace-overflow-before-identity", setup ++
    "out=note(1,'abc').replace(note(2,'a'),note(3,'a'),note(4,9223372036854775808))",
    .error (.replaceCountOverflow 9223372036854775808), [7], 1234⟩,
  ⟨"string-replace-negative-overflow-before-miss", setup ++
    "out=''.replace('a','b',note(1,-9223372036854775809))",
    .error (.replaceCountOverflow (-9223372036854775809)), [7], 1⟩,
  ⟨"string-replace-bool-count", setup ++ "out=7 if 'aa'.replace('a','x',note(1,True))=='xa' else 0",
    .error (.replaceCountType (.scalar (.bool true))), [7], 1⟩,
  ⟨"string-replace-none-count", setup ++ "out='aa'.replace('a','x',note(1,None))",
    .error (.replaceCountType (.scalar .none)), [7], 1⟩,
  ⟨"string-replace-missing-argument", setup ++ "out=note(1,'abc').replace(note(2,9))",
    .error (.arity .replace 1), [7], 12⟩,
  ⟨"string-replace-extra-before-type", setup ++ "out='abc'.replace(9,0,note(1,0),note(2,4))",
    .error (.arity .replace 4), [7], 12⟩,
  ⟨"string-replace-keywords-before-arity", setup ++ "out='abc'.replace(note(1,9),x=note(2,7))",
    .error (.keyword .replace), [7], 12⟩,
  ⟨"string-replace-named-count", setup ++ "out=7 if 'aa'.replace('a','x',count=note(1,1))=='xa' else 0",
    .error (.keyword .replace), [7], 1⟩,
  ⟨"string-replace-operand-error-before-dispatch", setup ++
    "out=note(1,'abc').replace(note(2,9),len(note(3,9)),note(4,0))", .error .argument, [7], 123⟩]

/-- Checked Starlark rejects the exact constructed byte count. Go admits it. -/
public def replaceSizeControl : MethodControl :=
  ⟨"string-replace-size-error-retains-edit", setup ++
    "def new():\n  alias.append(31)\n  return note(2,'x'*32768)\n" ++
    "out=len(note(1,'é').replace('',new()))",
    .error (.replaceSize 65538), [7,31], 12⟩

#guard stringReplaceControls.all runControl && runControl replaceSizeControl

#guard
  let select := "a='abc'.replace\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin (.stringReplace "abc")) (.builtin (.stringReplace "abc"))),
      some (.unhashableKey (.tuple _)) => true
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module
