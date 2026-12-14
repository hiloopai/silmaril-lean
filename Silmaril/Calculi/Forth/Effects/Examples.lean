module

meta import Silmaril.Calculi.Forth.Effects.Models
meta import Silmaril.Calculi.Forth.Concrete.Defs

/-! # Executable checks of open Forth, suspension and effects -/

namespace Silmaril.Calculi.Forth.Effects

private meta def rules : Rules Nat String Bool where
  dict n := lookup n [("read", [.prim true]), ("loop", [.call "loop"])]
  test := (· != 0)

-- Reading advances the counter. The failing operation clears the stack
-- and advances the counter too. Neither change is rolled back.
private meta def counter : Handler Nat Bool Nat
  | true, st => .ok ⟨st.world :: st.stack, st.world + 1⟩
  | false, st => .error .invalidOperand ⟨[], st.world + 1⟩

private meta def start : Config Nat String Bool Nat :=
  .start [.call "read", .prim true] [99] 3

#guard run rules counter 0 start = .inr start
#guard run rules counter 1 start = .inr ⟨⟨[.prim true], [99], [[.prim true]]⟩, 3⟩
#guard run rules counter 2 start = .inr ⟨⟨[], [3, 99], [[.prim true]]⟩, 4⟩
#guard run rules counter 5 start = .inl (.ok ⟨[4, 3, 99], 5⟩)
#guard run rules counter 12 (.start [.prim false, .prim true] [4] 3) =
  .inl (.error .invalidOperand ⟨[], 4⟩)
#guard run rules counter 12 (.start [.prim true, .call "missing"] [] 7) =
  .inl (.error .unknown ⟨[7], 8⟩)
#guard run rules counter 1 (.start [.branch "loop" "read"] [] 8) =
  .inl (.error .underflow ⟨[], 8⟩)
#guard run rules counter 6 (.start [.branch "loop" "read"] [0] 8) =
  .inl (.ok ⟨[8], 9⟩)

-- A refusal cannot be confused with a suspended configuration or a machine fault.
private meta def refuse : HandlerM Option Nat Bool Nat := fun _ _ => none

#guard runM rules refuse 1 start = some (.inr ⟨⟨[.prim true], [99], [[.prim true]]⟩, 3⟩)
#guard runM rules refuse 2 start = none
#guard runM rules refuse 1 (.start [.call "missing"] [] 3) = some (.inl (.error .unknown ⟨[], 3⟩))

-- Enumerate two possible replies to the same request.
private meta def alternatives : List (Result Nat String Bool Nat) :=
  letI : Monad List := { pure := fun a => [a], bind := fun xs f => xs.flatMap f }
  runM rules (fun _ st => [counter true st, counter false st]) 2 (.start [.prim true] [1] 0)

#guard alternatives = [.inl (.ok ⟨[0, 1], 1⟩), .inl (.error .invalidOperand ⟨[], 1⟩)]

-- A large computation carrier can handle small requests without lifting the word language.
private meta def large : Result Nat String Bool Nat :=
  letI : Monad (fun α : Type => ULift.{1} α) :=
    { pure := ULift.up, bind := fun a f => f a.down }
  (runM rules (fun p st => ULift.up (counter p st)) 5 start).down

#guard large = .inl (.ok ⟨[4, 3, 99], 5⟩)

private meta def dialect (src : String) (fuel : Nat) : Option (Reply Int Nat) :=
  match Concrete.parse src with
  | .error _ => none
  | .ok p =>
    match run (.ofMachine p.machine) (pureHandler p.machine) fuel (.start p.main [] 42) with
    | .inl t => some t
    | .inr _ => none

#guard dialect ": fact dup 0= if drop 1 else dup 1 - recurse * then ; 5 fact" 128 =
  some (.ok ⟨[120], 42⟩)
#guard dialect "8 0 /" 3 = some (.error .invalidOperand ⟨[0, 8], 42⟩)
#guard dialect ": loop recurse ; loop" 80 = none

end Silmaril.Calculi.Forth.Effects
