module

public import Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks
import all Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks

namespace Silmaril.Languages.Starlark.Frontend.Module

public def stringCharacterControls : List MethodControl := [
  ⟨"string-character-empty", setup ++
    "out=7 if not ''.isalpha() and not ''.isdigit() and not ''.isalnum() else 0", .ok 7, [7], 0⟩,
  ⟨"string-character-ascii", setup ++
    "out=7 if 'Az'.isalpha() and '09'.isdigit() and 'Az09'.isalnum() and " ++
    "not 'Az09'.isalpha() and not 'Az09'.isdigit() and not 'A_9'.isalnum() else 0", .ok 7, [7], 0⟩,
  ⟨"string-character-multibyte-letters", setup ++
    "out=7 if note(1,'é雪𐐷𝔘').isalpha() and 'ͅ'.isalpha()==False and not 'é🙂'.isalpha() else 0",
    .ok 7, [7], 1⟩,
  ⟨"string-character-decimal-digit-scripts", setup ++
    "out=7 if '٣७𝟖０'.isdigit() and '٣७𝟖０'.isalnum() and not '٣७𝟖０'.isalpha() and " ++
    "not '+٣'.isdigit() and not '٣ ७'.isdigit() else 0", .ok 7, [7], 0⟩,
  ⟨"string-character-letter-digit-union", setup ++
    "out=7 if '٣𐐷雪𝟖'.isalnum() and not '٣𐐷雪𝟖'.isalpha() and not '٣𐐷雪𝟖'.isdigit() and " ++
    "not '−雪'.isalnum() and not '雪🙂٣'.isalnum() else 0", .ok 7, [7], 0⟩,
  ⟨"string-character-decomposed-mark", setup ++
    "out=7 if 'é'.isalpha() and not 'é'.isalpha() and not 'é9'.isalnum() and not '٣́'.isdigit() else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-character-superscript-digit", setup ++
    "a=note(1,'²').isdigit()\nb=note(2,'²').isalnum()\n" ++
    "out=7 if not a and not b else (3 if a and b else 0)", .ok 7, [7], 12⟩,
  ⟨"string-character-other-numeric", setup ++
    "a=note(1,'Ⅷ').isalnum()\nb=note(2,'½').isalnum()\n" ++
    "out=(7 if not a and not b else (3 if a and b else 0)) if not 'Ⅷ½'.isdigit() else 0",
    .ok 7, [7], 12⟩,
  ⟨"string-character-unicode-version", setup ++
    "a=note(1,'𮯰').isalpha()\nb=note(2,'𮯰').isalnum()\n" ++
    "out=(7 if not a and not b else (3 if a and b else 0)) if not '𮯰'.isdigit() else 0",
    .ok 7, [7], 12⟩,
  ⟨"string-character-saved-receivers-and-spreads", setup ++
    "def run():\n  current='雪'\n  letters=note(1,current).isalpha\n  current='٣'\n" ++
    "  digits=note(2,current).isdigit\n  current='雪٣'\n  both=note(3,current).isalnum\n  current='🙂'\n" ++
    "  a=letters(*[], **{})\n  b=digits()\n  c=both()\n" ++
    "  return 7 if a and b and c and not current.isalnum() else 0\nout=run()", .ok 7, [7], 123⟩,
  ⟨"string-character-empty-spreads-retain-edit", setup ++
    "def args():\n  alias.append(31)\n  return note(2,[])\n" ++
    "out=7 if note(1,'雪٣').isalnum(*args(), **note(3,{})) else 0", .ok 7, [7,31], 123⟩,
  ⟨"string-character-arity-retains-edit", setup ++
    "def arg():\n  alias.append(31)\n  return note(2,None)\n" ++
    "out=note(1,'').isalpha(arg())", .error (.arity (.character .alpha) 1), [7,31], 12⟩,
  ⟨"string-character-multiple-positionals", setup ++ "out=note(1,'٣').isdigit(note(2,9),note(3,False))",
    .error (.arity (.character .digit) 2), [7], 123⟩,
  ⟨"string-character-keywords-before-arity", setup ++
    "out=note(1,'雪٣').isalnum(note(2,False),x=note(3,7))", .error (.keyword (.character .alnum)), [7], 123⟩,
  ⟨"string-character-operand-error-before-dispatch", setup ++
    "out=note(1,'雪').isalpha(len(note(2,9)),note(3,False))", .error .argument, [7], 12⟩]

#guard stringCharacterControls.all runControl

#guard ([.alpha, .digit, .alnum] : List Lists.StringCharacterClass).all fun kind =>
  let select := s!"a='雪'.{kind.name}\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin (.stringCharacter first a)) (.builtin (.stringCharacter second b))),
      some (.unhashableKey (.tuple _)) => first == kind && second == kind && a == b
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module
