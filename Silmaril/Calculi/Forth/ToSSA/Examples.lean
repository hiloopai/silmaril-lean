module

public import Silmaril.Calculi.Forth.ToSSA.Integer.Thms
public import Silmaril.Calculi.Forth.ToSSA.RoundTrip.Thms
public import Silmaril.Calculi.Forth.Premonoidal.Examples.Thms
meta import Silmaril.Calculi.Forth.ToSSA.Integer.Model

/-! # Batch Forth, ordered effects, and a failing arm -/

@[expose] public section
namespace Silmaril.Calculi.Forth.ToSSA.Examples

open Typed Isotope

-- Source text goes through the batch compiler, typed expansion and λSSA.
#guard Integer.run? ": sq dup * ; sq" [6, 7] = some [36, 7]
#guard Integer.run? ": s if 1 else 2 then ; s" [-1, 8] = some [1, 8]
#guard Integer.run? ": s if 1 else 2 then ; s" [0, 8] = some [2, 8]
#guard Integer.run? ": x 7 ; : y x ; : x 9 ; y x" = some [9, 7]
#guard Integer.run? "0 0= 4 swap" = some [-1, 4]
#guard Integer.run? "10 3 - 2 1 rot" = some [7, 1, 2]
#guard Integer.run? "1 2 2drop" [17] = some [17]
#guard Integer.run? "" [] = some []

-- Rejection by the front end or the input shape check.
#guard (Integer.compile? "1 swap").isNone
#guard (Integer.compile? "0 0= 2 *").isNone
#guard (Integer.compile? "8 0 /").isNone
#guard (Integer.compile? "8 2 /").isNone
#guard (Integer.compile? "missing-word").isNone
#guard (Integer.compile? ": x 7 ; x" [] (some 0)).isNone
#guard (Integer.compile? ": loop recurse ; loop").isNone
#guard (Integer.compile? ": s if 1 then ; 0 s").isNone
#guard (Integer.run? "drop" [3] [.flag]).isNone

open Premonoidal.Examples.EffectOrder (spec counter word fails clobber)

local instance (t : Unit) (a : Bool) : Decidable (spec.cell t a) := isTrue trivial

/-- The existing two nullary state operations leave the input cell intact. -/
def ordered (p q : Bool) : StateM Nat (Value Bool) :=
  let bad := pure (.unit : Value Bool)
  execute bad (assignment id counter bad) (compile ((word p).seq (word q))) (pack [true])

example : ordered true false 0 = (pack [true], 2) := rfl
example : ordered false true 0 = (pack [true], 1) := rfl

/-- A nullary handler that overwrites its suffix cannot be implemented
by any assignment to the prefix opcode. -/
theorem clobber_incompatible (op : LambdaSSA.Semantics.Erasure.Primitive Id (Op spec) Bool) :
    ¬ Compatible id clobber op := by
  intro h
  obtain ⟨_, _, tail⟩ := h.prim true ⟨[], []⟩ rfl Premonoidal.Data.empty
  cases congrArg Subtype.val (tail [()] (Premonoidal.Data.empty.push true))

/-- Only the true arm calls the failing primitive. -/
def machine : Machine Bool Bool Bool where
  dict yes := if yes then some [.prim true] else some []
  test := id
  applyPrim _ _ := .error .invalidOperand

def choose : Finite spec machine.dict [.branch true false] [(), ()] [()] :=
  .branch trivial (.call rfl (.prim ⟨⟨[], []⟩, rfl, [()], rfl, rfl⟩)) (.call rfl .skip)

def checked (arg : Value Bool) : Except Fault (Value Bool) :=
  let bad := Except.error Fault.underflow
  execute bad (assignment id fails bad) (compile choose) arg

theorem faults : ModelsExcept machine (Premonoidal.Concrete.handler fails) := by
  rintro p _ _ ⟨e, ok, t, rfl, rfl⟩ x
  rfl

theorem choose_iff (x : Stack spec [(), ()]) (r : Outcome Bool) :
    Eval machine ⟨choose.erase, x.val, []⟩ r ↔ checked (encode x) = pack <$> r :=
  eval_except_iff _ choose faults (assignment_compatible id fails _) x r

example : checked (pack [true, false]) = .error .invalidOperand := rfl
example : checked (pack [false, true]) = .ok (pack [true]) := rfl
example : checked .unit = .error .underflow := rfl

-- The nullary operation must receive unit, even if the stack has a tail.
example : assignment id fails (.error .underflow) (.prim true ⟨[], []⟩ rfl) (pack [true]) =
    .error .underflow := rfl

/-- Execute both compilers with a sentinel below the input packet. -/
def lowered (b : Bool) : Option (Effects.Reply (Control.Cell Bool) Unit) :=
  let op := partialOp (assignment id fails (.error .underflow))
  let arg := [Control.Cell.val (pack [b, true]), .flag true]
  match Effects.run Control.rules (Control.handler (fun _ => .unit) op) 64
      (.start (roundTrip choose) arg ()) with
  | .inl r => some r
  | .inr _ => none

example : lowered false = some (.ok ⟨[.jump 0 (pack [true]), .flag true], ()⟩) := rfl
example : (lowered true).map (fun r => match r with
    | .error e _ => some e
    | _ => none) = some (some .invalidOperand) := rfl

end Silmaril.Calculi.Forth.ToSSA.Examples
