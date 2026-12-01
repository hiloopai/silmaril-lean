module

public import Silmaril.Machine.DriverBag.Thms
public import Mathlib.Data.Finset.Lattice.Basic

/-! One level of typed action linking and selective inlining for driver bags. -/

@[expose] public section

namespace Silmaril.Machine.DriverBag.Inlining

open Silmaril.Semantics.TrackA.Interaction (Signature)

variable {Site A B World Event : Type} {Actions Base Exports : Signature.{0, 0}}

/-- A caller chooses stable site IDs for the calls it wants to select. Sites
may be shared across branches to select those calls together. -/
abbrev Located (Site : Type) (Actions : Signature.{0, 0}) : Signature.{0, 0} :=
  ⟨Site × Actions.Request, fun q => Actions.Response q.2⟩

/-- A linked term can call base imports and still use the wrappers at retained sites. -/
abbrev Linked (Site : Type) (Actions Base : Signature.{0, 0}) : Signature.{0, 0} :=
  ⟨Base.Request ⊕ (Located Site Actions).Request,
    fun | .inl q => Base.Response q | .inr q => (Located Site Actions).Response q⟩

/-- Each bound call has a body parameterized by the typed request, including
its arguments. The body can call the base imports and returns the original reply type. -/
abbrev Bindings (Site : Type) (Actions Base : Signature.{0, 0}) :=
  (q : (Located Site Actions).Request) → Program Base ((Located Site Actions).Response q)

/-- Boundary observations are appended after the selected provider body returns. -/
abbrev Mark (Site : Type) (Actions : Signature.{0, 0}) (Event : Type) :=
  (q : (Located Site Actions).Request) → (Located Site Actions).Response q → List Event

def Mark.hide [DecidableEq Site] (selected : Finset Site) (mark : Mark Site Actions Event) :
    Mark Site Actions Event := fun q reply => if q.1 ∈ selected then [] else mark q reply

def Bindings.link (bind : Bindings Site Actions Base) (env : Behavior Base World Event)
    (mark : Mark Site Actions Event) : Behavior (Located Site Actions) World Event where
  returns q w log reply final :=
    ∃ bodyLog, (bind q).Runs env w bodyLog reply final ∧ log = bodyLog ++ mark q reply
  total q w := (bind q).Total env w
  hasReturn {q} {_} h :=
    let ⟨log, reply, final, run⟩ := h.hasReturn
    ⟨log ++ mark q reply, reply, final, log, run, rfl⟩

def Bindings.linked (bind : Bindings Site Actions Base) (env : Behavior Base World Event)
    (mark : Mark Site Actions Event) : Behavior (Linked Site Actions Base) World Event where
  returns
    | .inl q => env.returns q
    | .inr q => (bind.link env mark).returns q
  total
    | .inl q => env.total q
    | .inr q => (bind.link env mark).total q
  hasReturn := by
    intro q _ h
    cases q with
    | inl => exact env.hasReturn h
    | inr => exact (bind.link env mark).hasReturn h

/-- Append a continuation to a base body embedded in the linked signature. -/
def Program.splice (body : Program Base A) (next : A → Program (Linked Site Actions Base) B) :
    Program (Linked Site Actions Base) B :=
  match body with
  | .ret a => next a
  | .call q k => .call (.inl q) fun reply => splice (k reply) next

/-- Replace selected wrappers by their bound provider bodies. Each provider
body is already in the base language. Only caller sites are selected here. -/
def Program.inline [DecidableEq Site] (bind : Bindings Site Actions Base) (selected : Finset Site) :
    Program (Located Site Actions) A → Program (Linked Site Actions Base) A
  | .ret a => .ret a
  | .call q k =>
    if q.1 ∈ selected then Program.splice (bind q) (fun reply => Program.inline bind selected (k reply))
    else .call (.inr q) fun reply => Program.inline bind selected (k reply)

def ProgramBag.inline [DecidableEq Site] {Private : Type}
    (bag : ProgramBag Exports (Located Site Actions) Private)
    (bind : Bindings Site Actions Base) (selected : Finset Site) :
    ProgramBag Exports (Linked Site Actions Base) Private :=
  ⟨fun q s => Program.inline bind selected (bag.body q s)⟩

/-- Ordinary effects and optional completed-call markers share an ordered list.
A marker retains the site, request and actual typed reply. -/
abbrev TraceEvent (Site : Type) (Actions : Signature.{0, 0}) (Event : Type) :=
  Event ⊕ (Located Site Actions).Exchange

def TraceEvent.effects (env : Behavior Base World Event) :
    Behavior Base World (TraceEvent Site Actions Event) where
  returns q w log reply final :=
    ∃ ordinary, env.returns q w ordinary reply final ∧ log = ordinary.map Sum.inl
  total := env.total
  hasReturn h :=
    let ⟨log, reply, final, run⟩ := env.hasReturn h
    ⟨log.map Sum.inl, reply, final, log, run, rfl⟩

def TraceEvent.marker : Mark Site Actions (TraceEvent Site Actions Event) :=
  fun q reply => [.inr ⟨q, reply⟩]

def TraceEvent.keep [DecidableEq Site] (hidden : Finset Site) :
    TraceEvent Site Actions Event → Bool
  | .inl _ => true
  | .inr exchange => decide (exchange.1.1 ∉ hidden)

/-- Hide completed-call markers at selected sites, keeping every ordinary effect
and the relative order of the remaining observations. -/
def TraceEvent.hide [DecidableEq Site] (hidden : Finset Site)
    (trace : List (TraceEvent Site Actions Event)) : List (TraceEvent Site Actions Event) :=
  trace.filter (TraceEvent.keep hidden)

end Silmaril.Machine.DriverBag.Inlining
