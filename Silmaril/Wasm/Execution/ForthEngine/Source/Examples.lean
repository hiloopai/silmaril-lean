module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Thms
meta import Silmaril.Wasm.Execution.ForthEngine.Source.Semantics

/-! # Examples of resident execution, including errors and nontermination -/

namespace Silmaril.Wasm.Execution.ForthEngine.Source.Examples

/-- The loop in `begin again` occupies one slot, followed by the implicit return. -/
public theorem spin_code :
    (assemble ⟨.again .empty, []⟩).map Resident.code = .ok [transfer .jump 0, returnOp] := by
  rfl

/-- This loop suspends at exactly the original state for *every* budget.
It neither calls a word nor allocates an additional return slot. -/
public theorem spin_run (b : Bounds) (env : Machine.Env) (xs : List Cell) (n : Nat) :
    let s : Machine.State := ⟨[transfer .jump 0, returnOp], 0, xs, []⟩
    Machine.run b env n s = (s, .ok) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

private meta def test (text : String) (expected : List Int) (status : Status := .halt)
    (fuel : Nat := 1000) (b : Bounds := .growing) (env : Machine.Env := {})
    (ws : Words.Table := []) : Bool := Id.run do
  let .ok p := parse ws text | return false
  let .ok r := compile ws text b.code.toNat | return false
  let (s, st) := run p b env fuel (p.main.enter [])
  let (t, tt) := Machine.run b env fuel { code := r.code }
  return st == status && tt == st && s.data.map BitVec.toInt == expected && s.data == t.data &&
    s.saved.length == t.ret.length

private meta def error (text : String) (limit : Nat := maxSlots.toNat)
    (ws : Words.Table := []) : Option Error :=
  match compile ws text limit with
  | .error e => some e
  | .ok _ => none

#guard test ": fact dup 2 < if drop 1 else dup 1 - recurse * then ; 12 fact" [479001600]
#guard test ": fib dup 2 < if exit then dup 1 - recurse swap 2 - recurse + ; 8 fib" [21]
#guard test ": gcd begin dup while swap over mod repeat drop ; 1071 462 gcd" [21]
#guard test ": sum 0 swap begin dup while tuck + swap 1 - repeat drop ; 100 sum" [5050] .halt 2000
#guard test ": pow2 1 swap begin dup 0= if drop exit then swap 2 * swap 1 - again ; 6 pow2" [64]
#guard test "5 begin 1 - dup 0= until" [0]
#guard test "begin again" [] .ok 100 ⟨2, 0, 0⟩
#guard test "0 if 1 else 2 if 3 else 4 then then" [3]
#guard test ": x 1 ; : old x ; : x x 2 + ; old x" [3, 1]
#guard test ": dup dup + ; 12 DUP ( comment\non two lines ) \\ discarded words\n 3 +" [27]
#guard test "4294967295 0 < 2147483647 1 + -7 3 / -7 3 mod" [-1, -2, -2147483648, -1]
#guard test "5 3 and 5 3 or 5 3 xor rot" [1, 6, 7]

-- Each stock word consumes one step. Only the final depth needs space.
#guard test "0 0=" [-1] .halt 3 ⟨3, 1, 0⟩
#guard test "1 0=" [0] .halt 3 ⟨3, 1, 0⟩
#guard test "1 2 nip" [2] .halt 4 ⟨4, 2, 0⟩
#guard test "1 2 tuck" [2, 1, 2] .halt 4 ⟨4, 3, 0⟩
#guard test "1 2 2dup 2drop" [2, 1] .halt 5 ⟨5, 4, 0⟩ {need := (· != 3)}
#guard test "0=" [] .underflow 1 ⟨2, 0, 0⟩
#guard test "1 2drop" [1] .underflow
#guard test "1 2 tuck" [2, 1] .dataLimit 3 ⟨4, 2, 0⟩
#guard test "1 2 2dup" [2, 1] .dataLimit 3 ⟨4, 3, 0⟩
#guard test "1 2 2dup" [2, 1] .allocation 3 .growing {need := (· ≤ 3)}

-- Limits and faults preserve the state reached immediately before the refusal.
#guard test "+ " [] .underflow
#guard test "if 3 then" [] .underflow
#guard test "7 0 /" [0, 7] .divZero
#guard test "-2147483648 -1 /" [-1, -2147483648] .divOverflow
#guard test "-2147483648 -1 mod" [0]
#guard test ": deep recurse ; deep" [] .returnLimit 100 ⟨20, 0, 7⟩
#guard test "begin 1 again" [1, 1, 1] .dataLimit 100 ⟨20, 3, 0⟩
#guard test "begin 1 again" [1, 1, 1] .allocation 100 .growing {need := (· ≤ 3)}
#guard test "1 2 +" [] .ok 0

#guard error ": step step ;" = some (.syntax (.unknown "step"))
#guard error ": broken if 2 ;" = some (.syntax (.missingEnd "then"))
#guard error "begin 1 while 2 until" = some (.syntax (.unexpected "until"))
#guard error "if else else then" = some (.syntax (.unexpected "else"))
#guard error "( missing" = some (.syntax (.missingEnd ")"))
#guard error "recurse" = some (.syntax (.unexpected "recurse"))
#guard error ": unused 1 ;" 2 = some (.codeSize 3 2)
#guard assemble ⟨.call 1, []⟩ = .error (.badCall 1)

private meta def imports : Words.Table :=
  [⟨"unused", "dict", "skip", ⟨0, 0⟩⟩, ⟨"Mix", "dict", "mix", ⟨2, 1⟩⟩]

private meta def provider : Machine.Env where
  arity i := if i == 1 then some (2, 1) else none
  invoke _ args q :=
    let value := args[0]?.getD 0 * 10 + args[1]?.getD 0
    ⟨List.replicate q value, List.length_replicate⟩

#guard test ": mIX mix 1 + ; 2 7 mix" [28] .halt 100 .growing provider imports
#guard test "6 mix" [6] .underflow 100 .growing provider imports
#guard test "mix" [] .unavailable 100 .growing {} imports
#guard error "" 100 [⟨"IF", "m", "f", ⟨0, 0⟩⟩] = some (.words .reservedName)
#guard error "" 100 [⟨"-1", "m", "f", ⟨0, 0⟩⟩] = some (.words .invalidName)
#guard error "" 100 (imports ++ imports) = some (.words .duplicateName)

/-- Load once. Re-enter the latest binding after a fault, then re-enter
again with the previous result still on the stack. -/
private meta def reuse : Bool := Id.run do
  let .ok r := compile [] ": f 1 + ; : f f 2 * ; : bad + ; 3 bad" | return false
  let some pc := r.entry? "F" | return false
  let (s, .underflow) := Machine.run .growing {} 100 { code := r.code } | return false
  if s.ret.isEmpty then return false
  let (s, .ok) := Machine.enter s pc | return false
  let (s, .halt) := Machine.run .growing {} 100 s | return false
  let (s, .ok) := Machine.enter s pc | return false
  let (s, .halt) := Machine.run .growing {} 100 s | return false
  return s.data == [18] && s.ret.isEmpty && r.entry? "missing" == none

#guard reuse

/-- Extend while an old call is suspended. Resume that call, run the new
top level and then add a recursive word in a third batch. -/
private meta def incremental : Bool := Id.run do
  let .ok r := compile [] ": inc 1 + ; : twice inc inc ; 3 twice" | return false
  let (paused, .ok) := Machine.run .growing {} 3 { code := r.code } | return false
  unless paused.ret.length == 2 do return false
  let .ok x := r.extend [] ": inc inc 10 + ; twice inc" | return false
  unless x.entry.toNat == r.code.length && x.resident.entry? "twice" == r.entry? "twice" do
    return false
  let (loaded, .ok) := load .growing (fun _ => {}) paused x.delta | return false
  unless loaded.code == x.resident.code do return false
  let (s, .halt) := Machine.run .growing {} 100 loaded | return false
  unless s.data == [5] do return false
  let (s, .ok) := Machine.enter s x.entry | return false
  let (s, .halt) := Machine.run .growing {} 100 s | return false
  unless s.data == [18] do return false
  let .ok y := x.resident.extend [] ": count dup if 1 - recurse else inc then ; count" | return false
  let (s, .ok) := load .growing (fun _ => {}) s y.delta | return false
  let (s, .ok) := Machine.enter s y.entry | return false
  let (s, .halt) := Machine.run .growing {} 1000 s | return false
  return s.data == [11] && y.resident.entry? "" == some y.entry

#guard incremental

-- Capacity counts both the old and new code. Ordinal zero is still the
-- original top level and each batch needs its own terminating return.
#guard (compile [] "1" >>= fun r => r.extend [] "2" 3) = .error (.codeSize 4 3)
#guard (compile [] ": x 1 ;" >>= fun r => r.extend [] "y") = .error (.syntax (.unknown "y"))

-- A refused batch installs only its successful prefix.
#guard load ⟨1, 1, 1⟩ (fun _ => {}) {} [returnOp, returnOp] =
  ({code := [returnOp]}, .codeLimit)
#guard load .growing (fun _ => {need := (· ≤ 1)}) {} [returnOp, returnOp] =
  ({code := [returnOp]}, .allocation)

end Silmaril.Wasm.Execution.ForthEngine.Source.Examples
