module

public import Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks
import all Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks

namespace Silmaril.Languages.Starlark.Frontend.Module

public def isSpaceInputLabel := "space-inputs"

/-- The shared corpus imports scalars that cannot be written as unescaped
single-line literals in the checked source profile. -/
public def isSpaceInputs : List (String × String) :=
  let fromScalars := fun ns => String.ofList (ns.map Char.ofNat)
  [("asciiSpaces", fromScalars [9, 10, 11, 12, 13, 32]),
   ("unicodeSpaces", fromScalars [133, 160, 5760, 8192, 8193, 8194, 8195, 8196,
     8197, 8198, 8199, 8200, 8201, 8202, 8232, 8233, 8239, 8287, 12288]),
   ("fileSep", fromScalars [28]), ("groupSep", fromScalars [29]),
   ("recordSep", fromScalars [30]), ("unitSep", fromScalars [31]),
   ("mongolianVowelSeparator", fromScalars [6158]), ("zeroWidthSpace", fromScalars [8203]),
   ("byteOrderMark", fromScalars [65279])]

private def host : Modules.Catalog := fun label =>
  if label = isSpaceInputLabel then
    some ⟨isSpaceInputs.map fun (name, value) => (name, .string value)⟩
  else none

private def withInputs (names : String) : String :=
  "load('" ++ isSpaceInputLabel ++ "', " ++ names ++ ")\n" ++ setup

public def stringIsSpaceControls : List MethodControl := [
  ⟨"string-isspace-ascii-and-empty", setup ++
    "out=7 if '   '.isspace() and not ''.isspace() and not 'x'.isspace() else 0", .ok 7, [7], 0⟩,
  ⟨"string-isspace-ascii-whitespace-controls", withInputs "'asciiSpaces'" ++
    "out=7 if note(1,asciiSpaces).isspace() else 0", .ok 7, [7], 1⟩,
  ⟨"string-isspace-unicode-whitespace", withInputs "'unicodeSpaces'" ++
    "out=7 if unicodeSpaces.isspace() and '  　'.isspace() else 0", .ok 7, [7], 0⟩,
  ⟨"string-isspace-mixed-scalars", withInputs "'unicodeSpaces'" ++
    "out=7 if not ('é'+unicodeSpaces).isspace() and not (unicodeSpaces+'🙂'+unicodeSpaces).isspace() " ++
    "and not (unicodeSpaces+'雪').isspace() else 0", .ok 7, [7], 0⟩,
  ⟨"string-isspace-lookalikes", withInputs "'mongolianVowelSeparator','zeroWidthSpace','byteOrderMark'" ++
    "out=7 if not mongolianVowelSeparator.isspace() and not zeroWidthSpace.isspace() and " ++
    "not byteOrderMark.isspace() else 0", .ok 7, [7], 0⟩,
  ⟨"string-isspace-c0-separators", withInputs "'fileSep','groupSep','recordSep','unitSep'" ++
    "a=note(1,fileSep).isspace()\nb=note(2,groupSep).isspace()\n" ++
    "c=note(3,recordSep).isspace()\nd=note(4,unitSep).isspace()\n" ++
    "out=7 if not (a or b or c or d) else (3 if a and b and c and d else 0)", .ok 7, [7], 1234⟩,
  ⟨"string-isspace-saved-receiver", setup ++
    "def run():\n  current=' '\n  saved=note(1,current).isspace\n  current='é'\n" ++
    "  return 7 if saved() and not current.isspace() else 0\nout=run()", .ok 7, [7], 1⟩,
  ⟨"string-isspace-empty-spreads-retain-edit", setup ++
    "def args():\n  alias.append(31)\n  return note(2,[])\n" ++
    "out=7 if note(1,' ').isspace(*args(), **note(3,{})) else 0", .ok 7, [7,31], 123⟩,
  ⟨"string-isspace-unary-arity-retains-edit", setup ++
    "def arg():\n  alias.append(31)\n  return note(2,None)\n" ++
    "out=note(1,'').isspace(arg())", .error (.arity .isspace 1), [7,31], 12⟩,
  ⟨"string-isspace-multiple-positionals", setup ++ "out=note(1,' ').isspace(note(2,9),note(3,False))",
    .error (.arity .isspace 2), [7], 123⟩,
  ⟨"string-isspace-keywords-before-arity", setup ++
    "out=note(1,' ').isspace(note(2,False),x=note(3,7))", .error (.keyword .isspace), [7], 123⟩,
  ⟨"string-isspace-operand-error-before-dispatch", setup ++
    "out=note(1,' ').isspace(len(note(2,9)),note(3,False))", .error .argument, [7], 12⟩]

#guard stringIsSpaceControls.all (runControlWith host)

#guard
  let select := "a=' '.isspace\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin (.stringIsSpace a)) (.builtin (.stringIsSpace b))),
      some (.unhashableKey (.tuple _)) => a == b
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module
