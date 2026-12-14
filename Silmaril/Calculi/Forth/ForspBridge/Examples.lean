module

public import Silmaril.Calculi.Forth.ForspBridge.Thms
meta import Silmaril.Calculi.Forth.ForspBridge.Defs

/-! # A recursive word whose flag comes from the outside world -/

@[expose] public section
namespace Silmaril.Calculi.Forth.ForspBridge.Examples

/-- The user word named "choose" is distinct from the host helper. -/
def loop : Embedding.Target Nat String Unit :=
  ⟨[("choose", [.prim (), .branch "choose" "stop"]), ("stop", [.lit 9])],
    fun _ _ => .error .invalidOperand, (· != 0)⟩

def start (w : Nat) : Effects.Config Nat String Unit Nat :=
  .start [.call "choose", .lit 7] [] w

/-- With arbitrary replies the number of calls is unbounded. -/
theorem loop_tree (w : Nat) :
    hide loop (ForspITree.denote rules (config loop (start w))) =
      some <$> Denotation.tree (source loop) (start w) :=
  hide_tree loop (start w)

def count : Effects.Handler Nat Unit Nat := fun _ s =>
  .ok ⟨s.world :: s.stack, s.world - 1⟩

def refuse : Effects.Handler Nat Unit Nat := fun _ s =>
  .error .invalidOperand ⟨42 :: s.stack, s.world + 1⟩

/-- A bounded, executable probe of the Forsp machine. Failure to finish
or to decode returns none. A guest fault returns some (.error ...). -/
def probe (h : Effects.Handler Nat Unit Nat) (c : Effects.Config Nat String Unit Nat) :
    Option (Effects.Reply Nat Nat) :=
  match Forsp.run rules (forward (m := Id) loop h) 100 (config loop c) with
  | .done s => decode (.ok s)
  | .error e s => decode (.error (e, s))
  | .more _ => none

#guard probe count (start 3) = some (.ok ⟨[7, 9], 0⟩)
#guard probe refuse (start 3) = some (.error .invalidOperand ⟨[42], 4⟩)
#guard probe count (.start [.call "absent"] [6] 2) = some (.error .unknown ⟨[6], 2⟩)
#guard probe count (.start [.branch "choose" "stop"] [] 1) = some (.error .underflow ⟨[], 1⟩)

end Silmaril.Calculi.Forth.ForspBridge.Examples
