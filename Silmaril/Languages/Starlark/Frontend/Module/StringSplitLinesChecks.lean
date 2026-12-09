module

public import Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks
import all Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks

namespace Silmaril.Languages.Starlark.Frontend.Module

public def splitLinesLabel := "line-inputs"

/-- The source grammar currently leaves escaped line breaks outside literals.
The checked consumer imports these ordinary string values through its catalog. -/
public def splitLinesInputs : List (String × String) :=
  [("lf", "\n"), ("leading", "\né"), ("trailing", "雪\n"), ("onlyLFs", "\n\n"),
   ("mixedLF", "é\n\n🙂\n雪"), ("accentLF", "é\n"), ("emojiLF", "🙂\n"),
   ("crText", "é\r🙂"), ("cr", "\r"), ("crlf", "\r\n"), ("snowCR", "雪\r"),
   ("snowCRLF", "雪\r\n"), ("crlfText", "\r\n雪\r\n"),
   ("unicodeSeparators", String.ofList ['é', Char.ofNat 0x85, '雪', Char.ofNat 0x2028, '🙂', Char.ofNat 0x2029, '終'])]

public def splitLinesOverLimit : List (String × String) :=
  [("wide", String.ofList (List.replicate 65537 '\n'))]

private def host (inputs : List (String × String)) : Modules.Catalog := fun label =>
  if label = splitLinesLabel then
    some ⟨inputs.map fun (name, value) => (name, .string value)⟩
  else none

private def withInputs (names : String) : String :=
  "load('" ++ splitLinesLabel ++ "', " ++ names ++ ")\n" ++ setup

private def freshSource := withInputs "'mixedLF'" ++
  "def flag():\n  alias.append(31)\n  return note(2,False)\n" ++
  "a=note(1,mixedLF).splitlines(flag())\nb=mixedLF.splitlines()\na[0]='changed'\n" ++
  "out=7 if a==['changed','','🙂','雪'] and b==['é','','🙂','雪'] else 0"

public def splitLinesControls : List MethodControl := [
  ⟨"string-splitlines-empty-and-no-delimiter", setup ++
    "out=7 if ''.splitlines()==[] and ''.splitlines(True)==[] and 'é🙂雪'.splitlines()==['é🙂雪'] else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-splitlines-leading-trailing-and-empty-lines", withInputs "'lf','leading','trailing','onlyLFs'" ++
    "out=7 if lf.splitlines()==[''] and leading.splitlines()==['','é'] and " ++
    "trailing.splitlines()==['雪'] and onlyLFs.splitlines()==['',''] else 0", .ok 7, [7], 0⟩,
  ⟨"string-splitlines-utf8-keepends-and-tail", withInputs "'mixedLF','accentLF','emojiLF','lf'" ++
    "out=7 if mixedLF.splitlines(note(1,True))==[accentLF,lf,emojiLF,'雪'] and " ++
    "mixedLF.splitlines(note(2,False))==['é','','🙂','雪'] else 0", .ok 7, [7], 12⟩,
  ⟨"string-splitlines-keepends-at-final-lf", withInputs "'lf','onlyLFs','trailing'" ++
    "out=7 if lf.splitlines(True)==[lf] and onlyLFs.splitlines(True)==[lf,lf] and " ++
    "trailing.splitlines(True)==[trailing] else 0", .ok 7, [7], 0⟩,
  ⟨"string-splitlines-bare-cr", withInputs "'crText'" ++
    "out=7 if crText.splitlines()==[crText] and crText.splitlines(True)==[crText] else 3", .ok 7, [7], 0⟩,
  ⟨"string-splitlines-crlf-without-ends", withInputs "'crlfText','cr','snowCR'" ++
    "out=7 if crlfText.splitlines()==[cr,snowCR] else 3", .ok 7, [7], 0⟩,
  ⟨"string-splitlines-crlf-with-ends", withInputs "'crlfText','crlf','snowCRLF'" ++
    "out=7 if crlfText.splitlines(True)==[crlf,snowCRLF] else 0", .ok 7, [7], 0⟩,
  ⟨"string-splitlines-unicode-separators", withInputs "'unicodeSeparators'" ++
    "out=7 if unicodeSeparators.splitlines()==[unicodeSeparators] else 3", .ok 7, [7], 0⟩,
  ⟨"string-splitlines-saved-receiver-and-spreads", withInputs "'mixedLF','accentLF','emojiLF','lf'" ++
    "def run():\n  current=mixedLF\n  saved=note(1,current).splitlines\n  current='x'\n" ++
    "  kept=saved(*[note(2,True)], **{})\n  plain=saved(*[], **{})\n" ++
    "  return 7 if kept==[accentLF,lf,emojiLF,'雪'] and plain==['é','','🙂','雪'] and current=='x' else 0\n" ++
    "out=run()", .ok 7, [7], 12⟩,
  ⟨"string-splitlines-fresh-results-retain-edit", freshSource, .ok 7, [7,31], 12⟩,
  ⟨"string-splitlines-int-keepends-retains-edit", withInputs "'trailing'" ++
    "def flag():\n  alias.append(31)\n  return note(2,1)\n" ++
    "out=7 if note(1,trailing).splitlines(flag())==[trailing] else 0",
    .error (.splitLinesKeepEndsType (int 1)), [7,31], 12⟩,
  ⟨"string-splitlines-none-on-empty-receiver", setup ++
    "out=7 if ''.splitlines(note(1,None))==[] else 0",
    .error (.splitLinesKeepEndsType (.scalar .none)), [7], 1⟩,
  ⟨"string-splitlines-string-keepends", withInputs "'trailing'" ++
    "out=7 if trailing.splitlines(note(1,'yes'))==[trailing] else 0",
    .error (.splitLinesKeepEndsType (.string "yes")), [7], 1⟩,
  ⟨"string-splitlines-arity-before-type", setup ++
    "out=note(1,'é').splitlines(note(2,9),note(3,True))",
    .error (.arity .splitlines 2), [7], 123⟩,
  ⟨"string-splitlines-keywords-before-arity", setup ++
    "out='é'.splitlines(9,note(1,False),x=note(2,7))", .error (.keyword .splitlines), [7], 12⟩,
  ⟨"string-splitlines-named-keepends", withInputs "'trailing'" ++
    "out=7 if trailing.splitlines(keepends=note(1,True))==[trailing] else 0",
    .error (.keyword .splitlines), [7], 1⟩,
  ⟨"string-splitlines-operand-error-before-dispatch", setup ++
    "out=note(1,'é').splitlines(len(note(2,9)),note(3,True))", .error .argument, [7], 12⟩,
  ⟨"string-splitlines-inclusive-list-bound", withInputs "'lf'" ++
    "out=len((lf*65536).splitlines(True))", .ok 65536, [7], 0⟩]

/-- Go and CPython return the extra field. Lean rejects it after seeing flag's effects. -/
public def splitLinesSizeControl : MethodControl :=
  ⟨"string-splitlines-size-error-retains-edit", withInputs "'wide'" ++
    "def flag():\n  alias.append(31)\n  return note(2,True)\nout=len(note(1,wide).splitlines(flag()))",
    .error (.splitSize 65537), [7,31], 12⟩

#guard splitLinesControls.all (runControlWith (host splitLinesInputs)) &&
  runControlWith (host splitLinesOverLimit) splitLinesSizeControl

#guard Id.run do
  let .ok parsed := parseUtf8 freshSource.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let .ok published state :=
    Modules.initializeModule resolved.program (host splitLinesInputs) resolved.source {} | return false
  let some (.list a) := published.exports.lookup "a" | return false
  let some (.list b) := published.exports.lookup "b" | return false
  return b == a + 1 &&
    state.heap[a]? == some ⟨.list [.string "changed", .string "", .string "🙂", .string "雪"], true⟩ &&
    state.heap[b]? == some ⟨.list [.string "é", .string "", .string "🙂", .string "雪"], true⟩

#guard
  let select := "a='abc'.splitlines\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin (.stringSplitLines a)) (.builtin (.stringSplitLines b))),
      some (.unhashableKey (.tuple _)) => a == b
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module
