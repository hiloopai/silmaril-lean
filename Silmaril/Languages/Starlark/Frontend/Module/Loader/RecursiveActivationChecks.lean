module

import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module.Loader.RecursiveActivationChecks

open Modules Functions Lists

private def profile : FileProfile := ⟨.pinnedGo, .pinnedGo, true⟩
private def parse := parseUtf8WithBareTupleValues profile
private def rec (raw : String) (limit : Fin 65) := do
  let graph ← prepareUsing parse #[⟨raw.toUTF8, []⟩] #[] #[true]
  return graph.loadWithRecursion limit 0

-- Sequential calls and binary sibling calls reuse their parent's allowance.
#guard match rec "def f(n):\n    if n == 0: return 1\n    return f(n-1) + f(n-1)\nx = f(3)\ny = f(3)\n" 4 with
  | .ok (.ok pub s) => pub.exports.lookup "x" == some (.scalar (.int 8)) &&
      pub.exports.lookup "y" == some (.scalar (.int 8)) && s.cache.map Prod.fst == [0]
  | _ => false

-- Operands and expansion preempt the guard; the guard preempts the binder.
private def missing := "def f(n):\n    return f()\nout = f(1)\n"
#guard match rec missing 1, rec missing 2, rec "def f(n):\n    return f(*n)\nout = f(1)\n" 1 with
  | .ok (.error (.initialization 0 (.runtime (.recursiveActivationLimit _))) low),
    .ok (.error (.initialization 0 (.runtime (.namedMissingArguments "f" ["n"]))) high),
    .ok (.error (.initialization 0 (.runtime .invalidStar)) bad) =>
      low.cache.isEmpty && high.cache.isEmpty && bad.cache.isEmpty
  | _, _, _ => false

#guard match rec "def f(n):\n    return f(fail(\"operand\"))\nout = f(1)\n" 1 with
  | .ok (.error (.initialization 0 (.runtime (.explicitFail bytes))) s) =>
    bytes == "fail: operand".toUTF8.data && s.cache.isEmpty && s.runtime.iterators.isEmpty
  | _ => false

private def mixed (producer consumer : Bool) := do
  let graph ← prepareUsing parse
    #[⟨"def p(n):\n    if n == 0: return 2\n    return p(n-1)\n".toUTF8, []⟩,
      ⟨"load(\"p.star\", \"p\")\nx = p(2)\n".toUTF8, [("p.star",0)]⟩] #[] #[producer, consumer]
  return graph.loadWithRecursion 3 1

-- The linked definition's entry, not the call site's entry, decides permission.
#guard match mixed true false, mixed false true with
  | .ok (.ok pub ok), .ok (.error (.initialization 1 (.runtime (.recursiveCall 0))) error) =>
      pub.exports.lookup "x" == some (.scalar (.int 2)) && ok.cache.map Prod.fst == [1,0] &&
        error.cache.map Prod.fst == [0]
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module.Loader.RecursiveActivationChecks
