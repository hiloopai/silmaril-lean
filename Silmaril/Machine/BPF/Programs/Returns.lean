module

public import Silmaril.Machine.BPF.Programs.Hooks

/-! Local return observations at the caller boundary, before aggregation or delivery. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Programs

inductive Verdict where
  | drop | pass | aborted | invalidDrop | transmit | redirect | reroute
  | next | reclassify | pipe | stolen | trap | useDefault
  | classId (id : UInt32)
  | capture (limit : Nat)
  | socketIndex (index : UInt32)
  | vote (allow : Bool)
  | egress (allow congestion : Bool)
  | bind (allow skipCheck : Bool)
  | needMore | frameLength (n : Nat) | errorCode (code : Int)
  | dissected | failed | fallback
  | record (keep : Bool) | session (observeReturn : Bool)
  | ignored | proceed | overrideValue (word : UInt64) | retry
  | boolean (answer : Bool) | targetValue (word : UInt64) | syscallValue (word : UInt32)
  deriving DecidableEq, Repr

/-- Positive socket-filter returns cap the retained length, subject to the caller's
minimum. A zero return rejects even when the minimum is positive. -/
def socketLength? (length minimum : Nat) (word : UInt64) : Option Nat :=
  let n := word.toUInt32.toNat
  if n = 0 then none else some (min length (max minimum n))

/-- An absent verdict denotes a result outside the selected profile. This function
interprets a scalar exit, without checking whether a program can produce it. -/
def ReturnRule.eval (rule : ReturnRule) (word : UInt64) : Option Verdict :=
  let u := word.toUInt32
  let n := u.toNat
  let signed := u.toInt32.toInt
  match rule with
  | .snaplen => some (if n = 0 then .drop else .capture n)
  | .socketIndex => some (.socketIndex u)
  | .eventArray => some (.record (n % 2 == 1))
  | .perfSample => some (.record (n != 0))
  | .ignored => some .ignored
  | .zero => if word.toNat = 0 then some .ignored else none
  | .sessionEntry => if word.toNat ≤ 1 then some (.session (n == 0)) else none
  | .classifier =>
      some (if n = 0 then .next else if signed = -1 then .useDefault else .classId u)
  | .directAction | .schedAction | .tcx | .netkit =>
      some <| match n with
      | 0 => .pass
      | 2 => .drop
      | 7 => .redirect
      | _ =>
          match rule, n with
          | .directAction, 4 => .stolen
          | .directAction, 8 => .trap
          | .schedAction, 1 => .reclassify
          | .schedAction, 3 => .pipe
          | .schedAction, _ => if signed = -1 then .useDefault else .next
          | .netkit, _ => if signed = -1 then .next else .invalidDrop
          | _, _ => .next
  | .xdp | .devmap | .cpumap =>
      some <| match n with
      | 0 => .aborted
      | 1 => .drop
      | 2 => .pass
      | 3 => if rule = .xdp then .transmit else .invalidDrop
      | 4 => if rule = .devmap then .invalidDrop else .redirect
      | _ => .invalidDrop
  | .lwtIn | .lwtOut | .lwtXmit | .seg6Local =>
      some <| match n with
      | 0 => .pass
      | 2 => .drop
      | 7 => if rule = .lwtIn ∨ rule = .lwtOut then .pass else .redirect
      | 128 => if rule = .seg6Local then .invalidDrop else
          if rule = .lwtOut then .pass else .reroute
      | _ => .invalidDrop
  | .flow => some (if n = 129 then .fallback else if n = 0 then .dissected else .failed)
  | .vote => if word.toNat ≤ 1 then some (.vote (n == 1)) else none
  | .mustPass => if word.toNat = 1 then some (.vote true) else none
  | .egress => if word.toNat ≤ 3 then some (.egress (n % 2 == 1) (n ≥ 2)) else none
  | .bind => if word.toNat ≤ 3 then some (.bind (n % 2 == 1) (n ≥ 2)) else none
  | .streamLength =>
      some (if signed < 0 then .errorCode signed else
        if n = 0 then .needMore else .frameLength n)
  | .skVerdict | .nfVerdict => if word.toNat ≤ 1 then some (if n = 0 then .drop else .pass) else none
  | .modifyReturn => some (if word = 0 then .proceed else .overrideValue word)
  | .iterator => if word.toNat ≤ 1 then some (if n = 0 then .proceed else .retry) else none
  | .errno =>
      if signed = 0 then some .proceed else
      if -4095 ≤ signed ∧ signed < 0 then some (.errorCode signed) else none
  | .boolean => if n ≤ 1 then some (.boolean (n == 1)) else none
  | .target => some (.targetValue word)
  | .syscall => some (.syscallValue u)

def Hook.exit? (hook : Hook) (word : UInt64) : Option Verdict :=
  hook.contract.returns.eval word

end Silmaril.Machine.BPF.Programs
