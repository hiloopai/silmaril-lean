module

public import Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks
import all Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks

namespace Silmaril.Languages.Starlark.Frontend.Module

public def stringCaseControls : List MethodControl := [
  ⟨"string-case-empty", setup ++
    "out=7 if not ''.islower() and not ''.isupper() and not ''.istitle() else 0", .ok 7, [7], 0⟩,
  ⟨"string-case-uncased-only", setup ++
    "out=7 if not '雪🙂-9'.islower() and not '雪🙂-9'.isupper() and not '雪🙂-9'.istitle() else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-case-stable-across-uncased", setup ++
    "out=7 if note(1,'aéσ-9雪').islower() and note(2,'AÉΣ-9雪').isupper() and " ++
    "not 'aéσ-9雪'.isupper() and not 'AÉΣ-9雪'.islower() else 0", .ok 7, [7], 12⟩,
  ⟨"string-case-mixed-mappings", setup ++
    "out=7 if not 'aÉσ'.islower() and not 'AéΣ'.isupper() and " ++
    "not 'Σσ'.isupper() and not 'σΣ'.islower() else 0", .ok 7, [7], 0⟩,
  ⟨"string-case-title-boundary-resets", setup ++
    "out=7 if 'Hello, World!'.istitle() and 'A9Bb'.istitle() and 'Ab🙂Cd'.istitle() and " ++
    "'9A-'.istitle() and not '---'.istitle() else 0", .ok 7, [7], 0⟩,
  ⟨"string-case-title-invalid-transitions", setup ++
    "out=7 if not 'AB'.istitle() and not 'A1b'.istitle() and not 'bA'.istitle() and " ++
    "not 'Abǅ'.istitle() else 0", .ok 7, [7], 0⟩,
  ⟨"string-case-titlecase-category", setup ++
    "out=7 if 'ǅuro'.istitle() and 'ǅ'.istitle() and not 'ǅ'.islower() and not 'ǅ'.isupper() and " ++
    "'Aﬃ'.istitle() else 0", .ok 7, [7], 0⟩,
  ⟨"string-case-non-ascii-uppercase-title", setup ++
    "a=note(1,'Élan').istitle()\nb=note(2,'Hello Élan').istitle()\n" ++
    "out=7 if not a and not b else (3 if a and b else 0)", .ok 7, [7], 12⟩,
  ⟨"string-case-ligature-fold", setup ++
    "a=note(1,'ﬃ').islower()\nb=note(2,'Aﬃ').isupper()\n" ++
    "out=7 if not a and b else (3 if a and not b else 0)", .ok 7, [7], 12⟩,
  ⟨"string-case-sharp-s-simple-mapping", setup ++
    "a=note(1,'ß').islower()\nb=note(2,'ß').isupper()\n" ++
    "out=7 if a and b else (3 if a and not b else 0)", .ok 7, [7], 12⟩,
  ⟨"string-case-title-combining-mark", setup ++
    "a=note(1,'Aͅb').istitle()\nb=note(2,'AͅB').istitle()\n" ++
    "out=7 if not a and b else (3 if a and not b else 0)", .ok 7, [7], 12⟩,
  ⟨"string-case-saved-receivers-and-spreads", setup ++
    "def run():\n  current='é'\n  lower=note(1,current).islower\n  current='Ω'\n" ++
    "  upper=note(2,current).isupper\n  current='ǅuro'\n  title=note(3,current).istitle\n  current='🙂'\n" ++
    "  a=lower(*[], **{})\n  b=upper()\n  c=title()\n" ++
    "  return 7 if a and b and c and not current.istitle() else 0\nout=run()", .ok 7, [7], 123⟩,
  ⟨"string-case-empty-spreads-retain-edit", setup ++
    "def args():\n  alias.append(31)\n  return note(2,[])\n" ++
    "out=7 if note(1,'ǅuro').istitle(*args(), **note(3,{})) else 0", .ok 7, [7,31], 123⟩,
  ⟨"string-case-arity-retains-edit", setup ++
    "def arg():\n  alias.append(31)\n  return note(2,None)\n" ++
    "out=note(1,'').islower(arg())", .error (.arity (.stringCase .lower) 1), [7,31], 12⟩,
  ⟨"string-case-multiple-positionals", setup ++ "out=note(1,'Ω').isupper(note(2,9),note(3,False))",
    .error (.arity (.stringCase .upper) 2), [7], 123⟩,
  ⟨"string-case-keywords-before-arity", setup ++
    "out=note(1,'ǅuro').istitle(note(2,False),x=note(3,7))", .error (.keyword (.stringCase .title)), [7], 123⟩,
  ⟨"string-case-operand-error-before-dispatch", setup ++
    "out=note(1,'é').islower(len(note(2,9)),note(3,False))", .error .argument, [7], 12⟩]

#guard stringCaseControls.all runControl

#guard ([.lower, .upper, .title] : List Lists.StringCasePredicate).all fun kind =>
  let select := s!"a='ǅ'.{kind.name}\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin (.stringCase first a)) (.builtin (.stringCase second b))),
      some (.unhashableKey (.tuple _)) => first == kind && second == kind && a == b
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module
