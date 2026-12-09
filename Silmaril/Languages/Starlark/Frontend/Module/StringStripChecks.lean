module

public import Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks
import all Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks

namespace Silmaril.Languages.Starlark.Frontend.Module

public def stringStripControls : List MethodControl := [
  ⟨"string-strip-unicode-whitespace", setup ++
    "out=7 if '  🙂雪　 '.strip()=='🙂雪' and ' 雪 🙂 '.strip()=='雪 🙂' else 0", .ok 7, [7], 0⟩,
  ⟨"string-strip-directional-defaults", setup ++
    "out=7 if '  雪 🙂  '.lstrip()=='雪 🙂  ' and '  雪 🙂  '.rstrip()=='  雪 🙂' else 0", .ok 7, [7], 0⟩,
  ⟨"string-strip-empty-and-wholly-whitespace", setup ++
    "out=7 if ''.strip()=='' and '  　'.strip()=='' and '  '.lstrip()=='' and '　 '.rstrip()=='' else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-strip-explicit-empty-cutset", setup ++
    "out=7 if '  🙂  '.strip(note(1,''))=='🙂' and '  🙂  '.lstrip(note(2,''))=='🙂  ' and " ++
    "'  🙂  '.rstrip(note(3,''))=='  🙂' else 3", .ok 7, [7], 123⟩,
  ⟨"string-strip-cutset-membership", setup ++
    "out=7 if 'abaabbcabba'.strip('bba')=='c' and 'é🙂🙂雪🙂é'.strip('🙂é🙂')=='雪' else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-strip-directional-utf8-cutsets", setup ++
    "out=7 if '🙂🙂é雪é'.lstrip('é🙂')=='雪é' and '🙂🙂é雪é'.rstrip('é🙂')=='🙂🙂é雪' else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-strip-combining-scalars", setup ++
    "out=7 if 'é'.strip('é')=='é' and 'é雪́e'.strip('é')=='雪' else 0", .ok 7, [7], 0⟩,
  ⟨"string-strip-nonempty-cutset-selects-own-members", setup ++
    "out=7 if ' é '.strip('é')==' é ' and 'é é'.strip('é')==' ' and '🙂'.strip('雪')=='🙂' else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-strip-wholly-in-cutset", setup ++
    "out=7 if '🙂éé'.strip('é🙂')=='' and 'é🙂'.lstrip('🙂é')=='' and 'é🙂'.rstrip('🙂é')=='' else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-strip-control-whitespace", setup ++
    "out=7 if ' \x1cé\x1c '.strip()== '\x1cé\x1c' and '\x1cé'.lstrip()=='\x1cé' else 3",
    .ok 7, [7], 0⟩,
  ⟨"string-strip-saved-receivers-and-spreads", setup ++
    "def run():\n  current='  🙂 '\n  both=note(1,current).strip\n  left=note(2,current).lstrip\n" ++
    "  right=note(3,current).rstrip\n  current='x'\n  a=both(*[], **{})\n" ++
    "  b=left(*[note(4,'  ')], **{})\n  c=right(note(5,'  '))\n" ++
    "  return 7 if a=='🙂' and b=='🙂 ' and c=='  🙂' and current=='x' else 0\nout=run()",
    .ok 7, [7], 12345⟩,
  ⟨"string-strip-success-retains-edit", setup ++
    "def cutset():\n  alias.append(31)\n  return note(2,'é')\n" ++
    "out=7 if note(1,'雪éé').rstrip(cutset())=='雪' else 0",
    .ok 7, [7,31], 12⟩,
  ⟨"string-strip-explicit-none-retains-edit", setup ++
    "def cutset():\n  alias.append(31)\n  return note(2,None)\n" ++
    "out=7 if note(1,' 雪　').strip(cutset())=='雪' else 0",
    .error (.stripCutsetType .both (.scalar .none)), [7,31], 12⟩,
  ⟨"string-strip-left-explicit-none", setup ++
    "out=7 if '  雪 '.lstrip(note(1,None))=='雪 ' else 0",
    .error (.stripCutsetType .left (.scalar .none)), [7], 1⟩,
  ⟨"string-strip-right-explicit-none", setup ++
    "out=7 if '  雪 '.rstrip(note(1,None))=='  雪' else 0",
    .error (.stripCutsetType .right (.scalar .none)), [7], 1⟩,
  ⟨"string-strip-tuple-cutset-rejected", setup ++ "out='é'.strip(note(1,('é','x')))",
    .error (.stripCutsetType .both (.tuple 0)), [7], 1⟩,
  ⟨"string-strip-int-cutset-on-empty-receiver", setup ++ "out=''.lstrip(note(1,9))",
    .error (.stripCutsetType .left (int 9)), [7], 1⟩,
  ⟨"string-strip-arity-before-type", setup ++ "out=note(1,'é').strip(note(2,9),note(3,0))",
    .error (.arity (.strip .both) 2), [7], 123⟩,
  ⟨"string-strip-keywords-before-arity", setup ++ "out='é'.rstrip(9,note(1,0),x=note(2,7))",
    .error (.keyword (.strip .right)), [7], 12⟩,
  ⟨"string-strip-operand-error-before-dispatch", setup ++
    "out=note(1,'é').lstrip(len(note(2,9)),note(3,0))", .error .argument, [7], 12⟩,
  ⟨"string-strip-utf8-result-length", setup ++ "out=len(' 🙂é　'.strip())", .ok 6, [7], 0⟩]

#guard stringStripControls.all runControl

#guard ([.both, .left, .right] : List Lists.StringStrip).all fun kind =>
  let select := s!"a='abc'.{kind.name}\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin (.stringStrip first a)) (.builtin (.stringStrip second b))),
      some (.unhashableKey (.tuple _)) => first == kind && second == kind && a == b
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module
