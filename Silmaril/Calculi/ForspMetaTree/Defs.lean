module

public import Silmaril.Calculi.ForspMeta.Spec
public import Silmaril.Calculi.ForspTyped.Partial.Defs

/-! # An unbounded Forsp self-interpreter -/

@[expose] public section
namespace Silmaril.Calculi.ForspMetaTree
open Forsp ForspMeta
open ForspTyped.Partial (Outcome result)

variable {S D P W : Type}

/-- Shared list storage with the bounded interpreter's alphabet. -/
abbrev host (S D P W : Type) : Carriers := Carriers.lists Name (Cell S D P W) Op Unit

abbrev HostConfig (S D P W : Type) := (host S D P W).Config
abbrev HostOutcome (S D P W : Type) := Outcome Name (Cell S D P W) Op Unit

/-- `swap` followed by the existing dispatch block. The pair label marks
the loop head for the proof. The machine ignores it when fetching code. -/
def loop : Val S D P W := .pair (.sym (.op (.word .swap))) Program.tick.object 1

/-- The constant occupies the counter slot expected by `tick`. No word
tests or decrements it. Live transitions call the loop thunk again. -/
def interpreter : Val S D P W := .pair (.data (.num 0)) (.pair loop Program.entry.object)

/-- Quote the entire guest configuration, including any pending returns. -/
def start (c : ListConfig S D P W) : HostConfig S D P W :=
  .start (.pair (.sym .quote) (.pair (.data (.result (.more c))) interpreter)) bindings [] ()

/-- Guest faults, like successes, are data returned normally by the host. -/
def encode (out : Outcome S D P W) : HostOutcome S D P W :=
  .ok ⟨(.fn, .closure loop bindings) :: bindings, [.data (.result (result out))], ()⟩

/-- Reject a host fault, a malformed stack or an encoded suspension. -/
def decode : HostOutcome S D P W → Option (Outcome S D P W)
  | .ok ⟨_, [.data (.result (.done st))], _⟩ => some (.ok st)
  | .ok ⟨_, [.data (.result (.error e st))], _⟩ => some (.error (e, st))
  | _ => none

universe v

/-- The portable primitive boundary, including control and the complete store. -/
abbrev GuestHandler (m : Type → Type v) (S D P W : Type) :=
  P → ListStore S D P W → m (Reply S D P W)

variable [DecidableEq S] {m : Type → Type v} [Monad m]

/-- Only `invoke` forwards a guest effect. Its entire reply is pushed as
data. All administrative operations are those of the bounded interpreter. -/
def forward (g : Rules S W) (h : GuestHandler m S D P W)
    (op : Op) (st : ForspMeta.State S D P W) : m (host S D P W).Reply :=
  match invocation op st.stack with
  | some (p, s, tail) => h p s >>= fun a => pure (.next, { st with stack := replyStack a tail })
  | none => pure (handler g (fun _ s => (.next, s)) op st)

/-- The budget belongs entirely to the host. A suspended run retains its
actual host configuration, ready for another `Forsp.run`. -/
def runHost (g : Rules S W) (h : ListHandler S D P W) (fuel : Nat) (c : ListConfig S D P W) :
    (host S D P W).Result :=
  run rules (handler g h) fuel (start c)

end Silmaril.Calculi.ForspMetaTree
