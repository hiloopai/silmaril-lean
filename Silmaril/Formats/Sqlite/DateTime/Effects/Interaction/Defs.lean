module

public import Silmaril.Formats.Sqlite.DateTime.Defs

/-! The requests used by SQLite's datetime effects and their ordered interpretations. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.DateTime.Effects

/-- Outputs read by SQLite on a successful VFS call. A failing legacy callback
must also initialize a non-NaN out-parameter for the C execution to be defined. -/
inductive VfsReply (α : Type) where
  | ok (value : α)
  | error (code : Int) (nonzero : code ≠ 0)

abbrev LegacyDay := {day : Float.Model // day.isNaN = false}

/-- The six `struct tm` fields consumed by `toLocaltime`, in the C coordinate
system. A successful provider supplies normalized month and day fields and
values within the C arithmetic domain. The remaining fields are unobserved. -/
structure BrokenDown where
  yearSince1900 : Int
  monthFromZero : Nat
  day : Nat
  hour : Int
  minute : Int
  second : Int
  deriving DecidableEq, Repr

/-- Decompose a nominal Unix whole second as Gregorian fields. Offset-based
providers apply their signed shift before this conversion. -/
def BrokenDown.ofUnixSecond (second : Int) : BrokenDown :=
  let date := Numeric.Gregorian.CivilDate.ofEpochDay (second / 86400)
  let within := second % 86400
  ⟨date.year - 1900, date.month - 1, date.day, within / 3600, (within / 60) % 60, within % 60⟩

inductive LocaltimeEntry where
  | localtimeR
  | localtimeS
  | staticBuffer (underMutex : Bool)
  | alternate (underMutex : Bool)
  deriving DecidableEq, Repr

inductive Request where
  | currentTimeInt64
  | currentTime
  | localtime (entry : LocaltimeEntry) (unixSecond : Int)
  deriving DecidableEq, Repr

def Request.Reply : Request → Type
  | .currentTimeInt64 => VfsReply Int64
  | .currentTime => VfsReply LegacyDay
  | .localtime .. => Option BrokenDown

structure Event where
  request : Request
  reply : request.Reply

/-- The continuation can choose the next request from the actual reply. -/
inductive Interaction (α : Type) where
  | done (result : α)
  | ask (request : Request) (resume : request.Reply → Interaction α)

namespace Interaction

def bind {α β : Type} (program : Interaction α) (next : α → Interaction β) : Interaction β :=
  match program with
  | .done result => next result
  | .ask request resume => .ask request fun reply => bind (resume reply) next

instance : Monad Interaction where
  pure := .done
  bind := bind

def call (request : Request) : Interaction request.Reply := .ask request .done

/-- State can include a script cursor or the full backend history. No
consistency between separate occurrences of a request is imposed. -/
abbrev Allows (σ : Type) :=
  σ → (request : Request) → request.Reply → σ → Prop

inductive Runs {α σ : Type} (allows : Allows σ) :
    Interaction α → σ → List Event → α → σ → Prop where
  | done (result : α) (state : σ) : Runs allows (.done result) state [] result state
  | ask {request : Request} {resume : request.Reply → Interaction α}
      {before after final : σ} {reply : request.Reply} {trace : List Event} {result : α}
      (step : allows before request reply after)
      (rest : Runs allows (resume reply) after trace result final) :
      Runs allows (.ask request resume) before (⟨request, reply⟩ :: trace) result final

def Allows.Total {σ : Type} (allows : Allows σ) : Prop :=
  ∀ state request, ∃ reply next, allows state request reply next

def Allows.Functional {σ : Type} (allows : Allows σ) : Prop :=
  ∀ state request left right nextLeft nextRight,
    allows state request left nextLeft → allows state request right nextRight →
    left = right ∧ nextLeft = nextRight

/-- Bound a request count along every reply path. The weight can project the
trace to a selected part of the backend interface. -/
def Bounded {α : Type} (weight : Request → Nat) (budget : Nat) :
    Interaction α → Prop
  | .done _ => True
  | .ask request resume =>
    weight request ≤ budget ∧
      ∀ reply, Bounded weight (budget - weight request) (resume reply)

abbrev Handler (σ : Type) := σ → (request : Request) → Option (request.Reply × σ)

def Handler.graph {σ : Type} (handler : Handler σ) : Allows σ :=
  fun state request reply next => handler state request = some (reply, next)

/-- Outer `none` means a request had no interpretation. A supplied failure
reply produces the same ordered event as a supplied success reply. -/
def run {α σ : Type} (handler : Handler σ) (program : Interaction α) (state : σ) :
    Option (List Event × α × σ) :=
  match program with
  | .done result => some ([], result, state)
  | .ask request resume => do
    let (reply, after) ← handler state request
    let (trace, result, final) ← run handler (resume reply) after
    return (⟨request, reply⟩ :: trace, result, final)

end Interaction
end Silmaril.Formats.Sqlite.DateTime.Effects
