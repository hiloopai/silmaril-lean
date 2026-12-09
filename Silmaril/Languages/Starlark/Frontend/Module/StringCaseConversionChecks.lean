module

public import Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks
import all Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks

namespace Silmaril.Languages.Starlark.Frontend.Module

public def stringCaseConversionControls : List MethodControl := [
  ⟨"string-conversion-empty", setup ++
    "out=7 if ''.lower()=='' and ''.upper()=='' and ''.capitalize()=='' and ''.title()=='' else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-conversion-simple-multibyte", setup ++
    "out=7 if note(1,'ÉΣ雪').lower()=='éσ雪' and note(2,'éσ雪').upper()=='ÉΣ雪' else 0", .ok 7, [7], 12⟩,
  ⟨"string-conversion-capitalize-first-scalar", setup ++
    "out=7 if 'ǳURO'.capitalize()=='ǲuro' and 'ǳURO'.upper()=='ǱURO' and " ++
    "'🙂ÉLAN'.capitalize()=='🙂élan' and ' ÉLAN'.capitalize()==' élan' else 0", .ok 7, [7], 0⟩,
  ⟨"string-conversion-title-word-boundaries", setup ++
    "out=7 if 'hELLo—wORLD ǳURO'.title()=='Hello—World ǲuro' and 'x2ÉLAN!'.title()=='X2Élan!' and " ++
    "'AͅB'.title()=='Aͅb' else 0", .ok 7, [7], 0⟩,
  ⟨"string-conversion-title-emitted-scalar", setup ++
    "out=7 if note(1,'ıB').title()=='Ib' and note(2,'ıB ıC').title()=='Ib Ic' else 0", .ok 7, [7], 12⟩,
  ⟨"string-conversion-title-lowered-emission", setup ++
    "a=note(1,'AİB').title()\nout=7 if a=='Aib' else (3 if a=='Ai̇b' else 0)", .ok 7, [7], 1⟩,
  ⟨"string-conversion-lower-simple", setup ++
    "a=note(1,'ΟΣ').lower()\nb=note(2,'İ').lower()\n" ++
    "out=7 if a=='οσ' and b=='i' else (3 if a=='ος' and b=='i̇' else 0)", .ok 7, [7], 12⟩,
  ⟨"string-conversion-upper-simple", setup ++
    "a=note(1,'Straße ﬃ').upper()\nout=7 if a=='STRAßE ﬃ' else (3 if a=='STRASSE FFI' else 0)",
    .ok 7, [7], 1⟩,
  ⟨"string-conversion-ligature-capitalize-and-title", setup ++
    "a=note(1,'ﬃABC').capitalize()\nb=note(2,'ﬃABC').title()\n" ++
    "out=7 if a=='ﬃabc' and b=='ﬃAbc' else (3 if a=='Ffiabc' and b=='Ffiabc' else 0)", .ok 7, [7], 12⟩,
  ⟨"string-conversion-saved-receivers-and-spreads", setup ++
    "def run():\n  current='É'\n  low=note(1,current).lower\n  current='é'\n  up=note(2,current).upper\n" ++
    "  current='ǳURO'\n  cap=note(3,current).capitalize\n  current='ÉLAN'\n  title=note(4,current).title\n" ++
    "  current='x'\n  a=low(*[], **{})\n  b=up()\n  c=cap()\n  d=title()\n" ++
    "  return 7 if a=='é' and b=='É' and c=='ǲuro' and d=='Élan' and current=='x' else 0\nout=run()",
    .ok 7, [7], 1234⟩,
  ⟨"string-conversion-empty-spreads-retain-edit", setup ++
    "def args():\n  alias.append(31)\n  return note(2,[])\n" ++
    "out=7 if note(1,'ǳURO').title(*args(), **note(3,{}))=='ǲuro' else 0", .ok 7, [7,31], 123⟩,
  ⟨"string-conversion-lower-inclusive-byte-bound", setup ++
    "out=7 if ('Ⱥ'*21845+'A').lower()==('ⱥ'*21845+'a') else 0", .ok 7, [7], 0⟩,
  ⟨"string-conversion-title-inclusive-byte-bound", setup ++
    "out=7 if ('ɐ-'*16384).title()==('Ɐ-'*16384) else 0", .ok 7, [7], 0⟩,
  ⟨"string-conversion-arity-retains-edit", setup ++
    "def arg():\n  alias.append(31)\n  return note(2,None)\n" ++
    "out=note(1,'').upper(arg())", .error (.arity (.stringCaseConversion .upper) 1), [7,31], 12⟩,
  ⟨"string-conversion-multiple-positionals", setup ++ "out=note(1,'ǳ').capitalize(note(2,9),note(3,False))",
    .error (.arity (.stringCaseConversion .capitalize) 2), [7], 123⟩,
  ⟨"string-conversion-keywords-before-arity", setup ++
    "out=note(1,'ǳURO').title(note(2,False),x=note(3,7))",
    .error (.keyword (.stringCaseConversion .title)), [7], 123⟩,
  ⟨"string-conversion-operand-error-before-dispatch", setup ++
    "out=note(1,'é').lower(len(note(2,9)),note(3,False))", .error .argument, [7], 12⟩]

public def caseConversionSizeControls : List MethodControl := [
  ⟨"string-conversion-lower-over-bound-retains-edit", setup ++
    "def receiver():\n  alias.append(31)\n  return note(2,'Ⱥ'*21846)\n" ++
    "out=7 if note(1,receiver)().lower().endswith('ⱥ') else 0",
    .error (.caseConversionSize 65538), [7,31], 12⟩,
  ⟨"string-conversion-title-over-bound-retains-edit", setup ++
    "def receiver():\n  alias.append(31)\n  return note(2,'ɐ-'*16385)\n" ++
    "out=7 if note(1,receiver()).title().endswith('Ɐ-') else 0",
    .error (.caseConversionSize 65540), [7,31], 21⟩]

public def caseConversionInputLabel := "case-input"
public def caseConversionInputs : List (String × String) :=
  [("wide", String.ofList (List.replicate 21846 'K'))]

public def caseConversionShrinkControl : MethodControl :=
  ⟨"string-conversion-shrinks-wide-input", "load('case-input','wide')\n" ++ setup ++
    "out=7 if wide.lower()=='k'*21846 else 0", .ok 7, [7], 0⟩

private def host : Modules.Catalog := fun label =>
  if label = caseConversionInputLabel then
    some ⟨caseConversionInputs.map fun (name, value) => (name, .string value)⟩
  else none

#guard stringCaseConversionControls.all runControl && caseConversionSizeControls.all runControl &&
  runControlWith host caseConversionShrinkControl

#guard ([.lower, .upper, .capitalize, .title] : List Lists.StringCaseConversion).all fun kind =>
  let select := s!"a='ǳ'.{kind.name}\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin (.stringCaseConversion first a)) (.builtin (.stringCaseConversion second b))),
      some (.unhashableKey (.tuple _)) => first == kind && second == kind && a == b
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module
