module

public import Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks
import all Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks

namespace Silmaril.Languages.Starlark.Frontend.Module

public def stringJoinControls : List MethodControl := [
  ⟨"string-join-utf8-list", setup ++
    "out=7 if note(1,'🙂').join(note(2,['é','雪','終']))=='é🙂雪🙂終' else 0", .ok 7, [7], 12⟩,
  ⟨"string-join-tuple-and-empty-separator", setup ++
    "out=7 if ''.join(('é','','雪'))=='é雪' and '🙂'.join(('雪',))=='雪' else 0", .ok 7, [7], 0⟩,
  ⟨"string-join-empty-carriers-and-elements", setup ++
    "out=7 if 'é'.join([])=='' and 'é'.join(())=='' and 'é'.join({})=='' and " ++
    "'é'.join(range(0))=='' and '🙂'.join(['','',''])=='🙂🙂' else 0", .ok 7, [7], 0⟩,
  ⟨"string-join-dictionary-key-order", setup ++
    "rows={'雪':False, 'é':[], '終':7}\nrows['雪']=9\n" ++
    "out=7 if '🙂'.join(note(1,rows))=='雪🙂é🙂終' else 0", .ok 7, [7], 1⟩,
  ⟨"string-join-saved-receiver-and-spreads", setup ++
    "def run():\n  current='🙂'\n  saved=note(1,current).join\n  current='x'\n" ++
    "  words=['é']\n  ref=words\n  ref.append('雪')\n  a=saved(*[note(2,words)], **{})\n" ++
    "  return 7 if a=='é🙂雪' and current=='x' else 0\nout=run()", .ok 7, [7], 12⟩,
  ⟨"string-join-reads-after-argument-edit", setup ++
    "words=['é','雪']\nref=words\ndef arg():\n  ref[0]='終'\n  alias.append(31)\n" ++
    "  return note(2,words)\nout=7 if note(1,'🙂').join(arg())=='終🙂雪' else 0", .ok 7, [7,31], 12⟩,
  ⟨"string-join-live-iterator-and-release", setup ++
    "def run():\n  words=['é','雪']\n  for word in words:\n" ++
    "    if '🙂'.join(words)!='é🙂雪':\n      return 0\n" ++
    "  words.append('終')\n  return 7 if ''.join(words)=='é雪終' else 0\nout=run()", .ok 7, [7], 0⟩,
  ⟨"string-join-first-bad-list-element", setup ++
    "def arg():\n  alias.append(31)\n  return ['é',note(2,False),note(3,9)]\n" ++
    "out=note(1,'🙂').join(arg())", .error (.joinElementType (.scalar (.bool false))), [7,31], 123⟩,
  ⟨"string-join-first-bad-dictionary-key", setup ++
    "out='🙂'.join({'é':9, 17:'yes', None:False})", .error (.joinElementType (int 17)), [7], 0⟩,
  ⟨"string-join-range-first-integer", setup ++ "out='🙂'.join(note(1,range(7,65540)))",
    .error (.joinElementType (int 7)), [7], 1⟩,
  ⟨"string-join-string-is-not-iterable", setup ++
    "out=7 if '🙂'.join(note(1,'é雪'))=='é🙂雪' else 0",
    .error (.joinIterableType (.string "é雪")), [7], 1⟩,
  ⟨"string-join-noniterable", setup ++ "out='é'.join(note(1,9))",
    .error (.joinIterableType (int 9)), [7], 1⟩,
  ⟨"string-join-missing-argument", setup ++ "out=note(1,'é').join()",
    .error (.arity .join 0), [7], 1⟩,
  ⟨"string-join-arity-before-type", setup ++ "out=note(1,'é').join(note(2,9),note(3,False))",
    .error (.arity .join 2), [7], 123⟩,
  ⟨"string-join-keywords-before-arity", setup ++ "out='é'.join(9,note(1,False),x=note(2,7))",
    .error (.keyword .join), [7], 12⟩,
  ⟨"string-join-operand-error-before-dispatch", setup ++ "out=note(1,'é').join(len(note(2,9)),note(3,False))",
    .error .argument, [7], 12⟩,
  ⟨"string-join-inclusive-byte-bound", setup ++
    "out=7 if 'é'.join(['é'*32767,''])=='é'*32768 else 0", .ok 7, [7], 0⟩,
  ⟨"string-join-element-error-before-size", setup ++ "out='🙂'.join(['é'*32768,'',note(1,False),note(2,9)])",
    .error (.joinElementType (.scalar (.bool false))), [7], 12⟩]

/-- Go and CPython allow the one extra byte. Reached edits are observable in all three. -/
public def joinSizeControl : MethodControl :=
  ⟨"string-join-size-error-retains-edit", setup ++
    "def arg():\n  alias.append(31)\n  return ['a'*65536,note(2,'')]\nout=len(note(1,'|').join(arg()))",
    .error (.joinSize 65537), [7,31], 12⟩

/-- The oracle tries a host mutation of the failed join's source afterward. -/
public def joinReleaseControl : MethodControl :=
  ⟨"string-join-releases-after-element-error", setup ++ "out=note(1,'é').join(note(2,alias))",
    .error (.joinElementType (int 7)), [7], 12⟩

/-- The temporary join guard cannot discharge the caller's active loop guard. -/
public def joinOuterGuardControl : MethodControl :=
  ⟨"string-join-preserves-outer-guard", setup ++
    "def run():\n  words=['é','雪']\n  for item in alias:\n" ++
    "    if '🙂'.join(note(1,words))=='é🙂雪':\n      alias.append(note(2,31))\n      return 7\n" ++
    "  return 0\nout=run()", .error (.iterating .append), [7], 12⟩

#guard stringJoinControls.all runControl && runControl joinSizeControl &&
  runControl joinReleaseControl && runControl joinOuterGuardControl

private def guardedState : Lists.State := {
  heap := #[⟨.list [.string "é", .string "雪"], true⟩,
    ⟨.list [Lists.Value.ofStringBytes #[195], int 7, .scalar .none], false⟩]
  iterators := [1, 0] }

-- The result and full state include any guards held before dispatch.
#guard
  let join := Functions.Builtins.stringJoinAt "🙂".toUTF8.data
  let keeps (reached : Lists.State) :=
    reached.heap == guardedState.heap && reached.iterators == guardedState.iterators
  (match join (.list 0) guardedState with
   | .ok (.string text) reached => text == "é🙂雪" && keeps reached
   | _ => false) &&
  (match join (.list 1) guardedState with
   | .error (.stringJoinElementType value) reached => value == int 7 && keeps reached
   | _ => false) &&
  (match join (.list 2) guardedState with
   | .error (.danglingAddress 2) reached => keeps reached
   | _ => false)

#guard
  let select := "a='abc'.join\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin (.stringJoin a)) (.builtin (.stringJoin b))),
      some (.unhashableKey (.tuple _)) => a == b
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module
