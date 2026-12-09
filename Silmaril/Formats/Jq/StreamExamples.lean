module

import Silmaril.Formats.Jq.Stream
meta import Silmaril.Formats.Jq.Stream

/-!
# Executable tests for `Silmaril.Formats.Jq.Stream` (`input` / `inputs`)

All expected outputs, cursor states, and error ordering are cross-checked against
the pinned official `jq-1.8.1` Linux binary (`jq-linux-amd64`, SHA-256
`020468de7539ce70ef1bceaf7cde2e8c4f2ca6c3afb84642aabc5c97d9fc2a0d`).

A Silmaril addition.
-/

namespace Silmaril.Formats.Jq.Stream.Examples

open Silmaril.Formats.Jq
open Silmaril.Formats.Jq.Stream

private def jNum (n : Int) : Lean.Json := Lean.Json.num (Lean.JsonNumber.fromInt n)
private def jArr (xs : List Lean.Json) : Lean.Json := Lean.Json.arr xs.toArray
private def jObj (kvs : List (String × Lean.Json)) : Lean.Json := Lean.Json.mkObj kvs

private def vals (xs : List Int) : InputStream Lean.Json :=
  xs.map fun n => .value (jNum n)

private def runNullIn (src : String) (s : InputStream Lean.Json) :
    Option (List Lean.Json × InputStream Lean.Json) :=
  match runStream src (.null : Lean.Json) s with
  | .ok { outcome := { outputs := xs, error? := none }, rest := r } => some (xs, r)
  | _ => none

/-! ## Shared cursor across `,`, `|`, binary ops, constructors, and `if` -/

-- `printf '1\n2\n3\n' | jq -cn '[inputs]'` => `[1,2,3]`, cursor empty.
#guard runNullIn "[inputs]" (vals [1, 2, 3]) == some ([jArr [jNum 1, jNum 2, jNum 3]], [])

-- `printf '1\n2\n3\n' | jq -cn 'input, input'` => `1`, `2`, cursor `[3]`.
#guard runNullIn "input, input" (vals [1, 2, 3]) == some ([jNum 1, jNum 2], vals [3])

-- `printf '1\n2\n3\n' | jq -cn '(input | . * 10), input'` => `10`, `2`, cursor `[3]`.
#guard runNullIn "(input | . * 10), input" (vals [1, 2, 3]) == some ([jNum 10, jNum 2], vals [3])

-- `printf '1\n2\n3\n' | jq -cn 'input + input'` => `3`, cursor `[3]`.
#guard runNullIn "input + input" (vals [1, 2, 3]) == some ([jNum 3], vals [3])

-- `printf '1\n2\n3\n' | jq -cn 'if true then input else empty end, input'` => `1`, `2`, cursor `[3]`.
#guard runNullIn "if true then input else empty end, input" (vals [1, 2, 3]) ==
  some ([jNum 1, jNum 2], vals [3])

-- `printf '1\n2\n3\n' | jq -cn '{a: input, b: input}'` => `{"a":1,"b":2}`, cursor `[3]`.
#guard runNullIn "{a: input, b: input}" (vals [1, 2, 3]) ==
  some ([jObj [("a", jNum 1), ("b", jNum 2)]], vals [3])

-- `printf '1\n2\n3\n' | jq -cn 'reduce inputs as $x (0; . + $x)'` => `6`, cursor empty.
#guard runNullIn "reduce inputs as $x (0; . + $x)" (vals [1, 2, 3]) == some ([jNum 6], [])

/-! ## EOF, `try/catch`, parse errors, and lazy `inputs | ...` with `label`/`break` -/

-- `printf '' | jq -cn '[inputs]'` => `[]`.
#guard runNullIn "[inputs]" [] == some ([jArr []], [])

-- `printf '' | jq -cn 'try input catch .'` => `"break"`.
#guard runNullIn "try input catch ." [] == some ([.str "break"], [])

-- `printf '1\n' | jq -cn 'try (input, input) catch .'` => `1`, `"break"`.
#guard runNullIn "try (input, input) catch ." (vals [1]) == some ([jNum 1, .str "break"], [])

-- `printf '1\n2\n' | jq -cn 'input, (try input catch "eof"), (try input catch "eof2")'` => `1`, `2`, `"eof2"`.
#guard runNullIn "input, (try input catch \"eof\"), (try input catch \"eof2\")" (vals [1, 2]) ==
  some ([jNum 1, jNum 2, .str "eof2"], [])

-- `printf '1\n2\n' | jq -cn 'input, input, input'` => outputs `[1, 2]`, error `inputEof`.
#guard
  match runStream "input, input, input" (.null : Lean.Json) (vals [1, 2]) with
  | .ok { outcome := { outputs := xs, error? := some .inputEof }, rest := [] } =>
    xs == [jNum 1, jNum 2]
  | _ => false

-- Lazy `inputs | ...` with `label`/`break`: `4` stays unconsumed in the shared cursor!
-- `printf '1\n2\n3\n4\n' | jq -cn '([label $out | inputs | if . > 2 then break $out else . end]), input'` => `[1,2]`, `4`.
#guard runNullIn
  "([label $out | inputs | if . > 2 then break $out else . end]), input" (vals [1, 2, 3, 4]) ==
  some ([jArr [jNum 1, jNum 2], jNum 4], [])

-- Parse error in input stream: `try inputs catch .` emits prior values, catches error, preserves tail.
#guard
  let s : InputStream Lean.Json := [.value (jNum 1), .parseError "bad token", .value (jNum 2)]
  runNullIn "try inputs catch ." s == some ([jNum 1, .str "bad token"], [.value (jNum 2)])

/-! ## Top-level non-`-n` consumption loop (`runStreamLoop`) -/

-- `printf '1\n2\n3\n4\n' | jq -c '[., input]'` => `[1,2]`, `[3,4]`, cursor empty.
#guard
  match compile "[., input]" with
  | .ok c =>
    let r := runStreamLoop c (vals [1, 2, 3, 4])
    r == StreamOutcome.ok [jArr [jNum 1, jNum 2], jArr [jNum 3, jNum 4]] []
  | .error _ => false

/-! ## Conservative `mayPullStream` static check (including user `def`s) -/

#guard (compile "1 + 2").map (fun c => mayPullStream c.expr) == .ok false
#guard (compile "def f: . + 1; f").map (fun c => mayPullStream c.expr) == .ok false
#guard (compile "def f: input; f").map (fun c => mayPullStream c.expr) == .ok true
#guard (compile "def g(h): h; g(inputs)").map (fun c => mayPullStream c.expr) == .ok true
#guard (compile "if false then input else 1 end").map (fun c => mayPullStream c.expr) == .ok true

end Silmaril.Formats.Jq.Stream.Examples
