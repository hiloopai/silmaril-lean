module

public import Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks
import all Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks

namespace Silmaril.Languages.Starlark.Frontend.Module

public def stringRemoveAffixControls : List MethodControl := [
  ⟨"string-remove-affix-repeated-once", setup ++
    "out=7 if 'bbaa'.removeprefix('b')=='baa' and 'bbaa'.removesuffix('a')=='bba' else 0", .ok 7, [7], 0⟩,
  ⟨"string-remove-affix-overlapping-ends", setup ++
    "out=7 if 'ababa'.removeprefix('aba')=='ba' and 'ababa'.removesuffix('aba')=='ab' else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-remove-affix-only-at-selected-end", setup ++
    "out=7 if '雪abé'.removeprefix('ab')=='雪abé' and '雪abé'.removesuffix('ab')=='雪abé' else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-remove-affix-too-long", setup ++
    "out=7 if 'é'.removeprefix('éé')=='é' and ''.removesuffix('é')=='' else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-remove-affix-empty", setup ++
    "out=7 if 'é🙂'.removeprefix('')=='é🙂' and 'é🙂'.removesuffix('')=='é🙂' and ''.removeprefix('')=='' else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-remove-affix-multibyte-cuts", setup ++
    "out=7 if '🙂é雪🙂'.removeprefix('🙂é')=='雪🙂' and '🙂é雪🙂'.removesuffix('雪🙂')=='🙂é' else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-remove-affix-whole-receiver", setup ++
    "out=7 if '雪é'.removeprefix('雪é')=='' and '🙂é'.removesuffix('🙂é')=='' else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-remove-affix-unnormalized-unicode", setup ++
    "out=7 if 'é'.removeprefix('é')=='é' and '🙂é'.removesuffix('é')=='🙂' else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-remove-affix-saved-receivers-and-spreads", setup ++
    "def run():\n  current='é🙂é'\n  left=note(1,current).removeprefix\n  right=note(2,current).removesuffix\n" ++
    "  current='x'\n  a=left(*[note(3,'é')], **{})\n  b=right(note(4,'é'))\n" ++
    "  return 7 if a=='🙂é' and b=='é🙂' and current=='x' else 0\nout=run()",
    .ok 7, [7], 1234⟩,
  ⟨"string-remove-affix-success-retains-edit", setup ++
    "def suffix():\n  alias.append(31)\n  return note(2,'雪')\n" ++
    "out=7 if note(1,'a雪').removesuffix(suffix())=='a' else 0",
    .ok 7, [7,31], 12⟩,
  ⟨"string-remove-affix-utf8-result-lengths", setup ++
    "out=len('é🙂雪'.removeprefix(note(1,'é')))*10+len('é🙂雪'.removesuffix(note(2,'雪')))",
    .ok 76, [7], 12⟩,
  ⟨"string-remove-affix-tuple-rejected", setup ++
    "out='éx'.removeprefix(note(1,('é','x')))",
    .error (.removeAffixType .prefix (.tuple 0)), [7], 1⟩,
  ⟨"string-remove-affix-type-error-retains-edit", setup ++
    "def suffix():\n  alias.append(31)\n  return note(2,9)\nout=note(1,'').removesuffix(suffix())",
    .error (.removeAffixType .suffix (int 9)), [7,31], 12⟩,
  ⟨"string-remove-affix-missing-argument", setup ++ "out=note(1,'abc').removesuffix()",
    .error (.arity (.removeAffix .suffix) 0), [7], 1⟩,
  ⟨"string-remove-affix-arity-before-type", setup ++
    "out=note(1,'abc').removeprefix(note(2,9),note(3,0))",
    .error (.arity (.removeAffix .prefix) 2), [7], 123⟩,
  ⟨"string-remove-affix-keywords-before-arity", setup ++
    "out='abc'.removesuffix(9,note(1,0),x=note(2,7))",
    .error (.keyword (.removeAffix .suffix)), [7], 12⟩,
  ⟨"string-remove-affix-operand-error-before-dispatch", setup ++
    "out=note(1,'abc').removeprefix(len(note(2,9)),note(3,0))", .error .argument, [7], 12⟩]

/-- Go can remove an isolated leading byte and return the remaining fragment.
CPython uses the whole code point. Checked Starlark reaches the method's
existing text-only affix check, which rejects the raw argument. -/
public def removeAffixRawByteControl : MethodControl :=
  ⟨"string-remove-affix-raw-byte-affix", setup ++
    "result=note(1,'éx').removeprefix(note(2,'é')[0])\nout=7 if result=='x' else (3 if len(result)==2 else 0)",
    .error (.removeAffixType .prefix (Lists.Value.ofStringBytes #[195])), [7], 12⟩

#guard stringRemoveAffixControls.all runControl && runControl removeAffixRawByteControl

#guard ([.prefix, .suffix] : List Lists.StringAffix).all fun kind =>
  let select := s!"a='abc'.{kind.removeName}\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin (.stringRemoveAffix left a)) (.builtin (.stringRemoveAffix right b))),
      some (.unhashableKey (.tuple _)) => left == kind && right == kind && a == b
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module
