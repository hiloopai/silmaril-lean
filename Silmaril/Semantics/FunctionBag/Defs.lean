module

public import Mathlib.Basic.Rel
public import Silmaril.Semantics.CallComponent.Defs
public import Silmaril.Semantics.Function.Defs

/-! Function bags carry finite interfaces and independent body representations.
A cut describes possible dispatch. Operational coverage is a separate premise. -/

@[expose] public section
namespace Silmaril.Semantics.FunctionBag

/-- Identity in a fixed inventory. Neither a symbol nor a placed address is an ID. -/
structure FunctionId where
  owner : Nat
  slot : Nat
  deriving DecidableEq, Repr

structure Import (ABI Effect : Type) where
  cut : CallComponent.Import FunctionId Nat
  symbol : String
  abi : ABI
  effects : List Effect
  deriving DecidableEq

structure Export (ABI Effect : Type) where
  cut : CallComponent.Entry FunctionId Nat
  symbol : String
  abi : ABI
  effects : List Effect
  deriving DecidableEq

structure Wire where
  caller : FunctionId
  site : Nat
  target : FunctionId
  deriving DecidableEq, Repr

structure Shape (ABI Effect : Type) where
  members : List FunctionId
  wires : List Wire
  imports : List (Import ABI Effect)
  exports : List (Export ABI Effect)
  effects : List Effect

variable {ABI Effect Place : Type} {s t : Shape ABI Effect}

/-- Collect sibling inventories before choosing any bindings. Validate the
result to check global identities, port names and endpoints. -/
def Shape.append (left right : Shape ABI Effect) : Shape ABI Effect where
  members := left.members ++ right.members
  wires := left.wires ++ right.wires
  imports := left.imports ++ right.imports
  exports := left.exports ++ right.exports
  effects := left.effects ++ right.effects

def Shape.Valid (s : Shape ABI Effect) : Prop :=
  s.members.Nodup ∧ (s.imports.map (·.cut.name)).Nodup ∧
  (s.exports.map (·.cut.name)).Nodup ∧
  (∀ w ∈ s.wires, w.caller ∈ s.members ∧ w.target ∈ s.members) ∧
  (∀ i ∈ s.imports, i.cut.fromSite.1 ∈ s.members ∧ ∀ e ∈ i.effects, e ∈ s.effects) ∧
  (∀ o ∈ s.exports, o.cut.target ∈ s.members ∧ ∀ e ∈ o.effects, e ∈ s.effects)

instance [DecidableEq ABI] [DecidableEq Effect] (s : Shape ABI Effect) : Decidable s.Valid := by
  unfold Shape.Valid
  infer_instance

/-- Residual material stays available to coverage proofs, e.g. code in unnamed
extents, data, padding or overlapping candidates. -/
structure Bag (s : Shape ABI Effect) (Body Residual : Type) where
  body : {f // f ∈ s.members} → Body
  residual : List Residual

/-- Project a selected finite inventory into the existing function relation.
The identity map and source context are supplied by the extraction adapter. -/
def Bag.decomposition {sig : Function.Signature} {Residual : Type} (bag : Bag s sig.Body Residual)
    (identify : FunctionId → sig.Internal) : Function.Decomposition sig :=
  fun name row => ∃ f, identify f.val = name ∧ bag.body f = row

/-- Raw proposals at a fixed source and target, ordered by inclusion. -/
abbrev Bag.Rel (s t : Shape ABI Effect) (Body Residual Body' Residual' : Type) :=
  SetRel (Bag s Body Residual) (Bag t Body' Residual')

structure Binding (ABI Effect : Type) where
  required : Import ABI Effect
  offered : Export ABI Effect

def Binding.wire (b : Binding ABI Effect) : Wire :=
  ⟨b.required.cut.fromSite.1, b.required.cut.fromSite.2, b.offered.cut.target⟩

/-- The finite slice binds exact targets. An unresolved target set (`none`)
needs separate coverage evidence before it can be represented by an exact port. -/
def Binding.Compatible (s : Shape ABI Effect) (b : Binding ABI Effect) : Prop :=
  b.required ∈ s.imports ∧ b.offered ∈ s.exports ∧
  b.required.cut.target = some b.offered.cut.target ∧
  b.required.symbol = b.offered.symbol ∧ b.required.abi = b.offered.abi ∧
  (∀ e ∈ b.offered.effects, e ∈ b.required.effects) ∧
  b.wire.caller.owner ≠ b.wire.target.owner ∧
  (b.offered.cut.fromSite = none ∨ b.offered.cut.fromSite = some b.required.cut.fromSite)

instance [DecidableEq ABI] [DecidableEq Effect] (s : Shape ABI Effect) (b : Binding ABI Effect) :
    Decidable (b.Compatible s) := by
  unfold Binding.Compatible
  infer_instance

def planValid (s : Shape ABI Effect) (bindings : List (Binding ABI Effect)) : Prop :=
  (bindings.map (·.required.cut.name)).Nodup ∧ ∀ b ∈ bindings, b.Compatible s

instance [DecidableEq ABI] [DecidableEq Effect] (s : Shape ABI Effect)
    (bindings : List (Binding ABI Effect)) : Decidable (planValid s bindings) := by
  unfold planValid
  infer_instance

/-- Placement can check a collective layout. The per-binding policy can
also require visibility, ownership, ABI-side invariants or dependency pins. -/
structure LinkPolicy (ABI Effect Place : Type) where
  permits : Binding ABI Effect → Prop
  placed : Place → List (Binding ABI Effect) → Prop

/-- Linking chooses a resolution and placement while keeping the boundary. -/
structure LinkWitness (s : Shape ABI Effect) (policy : LinkPolicy ABI Effect Place) where
  bindings : List (Binding ABI Effect)
  placement : Place
  checked : planValid s bindings
  permits : ∀ b ∈ bindings, policy.permits b
  placed : policy.placed placement bindings

variable {policy : LinkPolicy ABI Effect Place}

def LinkWitness.resolve (w : LinkWitness s policy) (name : String) : Option (Binding ABI Effect) :=
  w.bindings.find? fun b => b.required.cut.name == name

def LinkWitness.remaining (w : LinkWitness s policy) : List (Import ABI Effect) :=
  s.imports.filter fun i => (w.resolve i.cut.name).isNone

/-- Flattening discharges the resolved imports and hides their site-scoped
ingress entries when no import at their originating site remains. Ambient
export aliases, members and effects survive. -/
def LinkWitness.flatten [DecidableEq ABI] [DecidableEq Effect] (w : LinkWitness s policy) :
    Shape ABI Effect :=
  { s with
    wires := s.wires ++ w.bindings.map Binding.wire
    imports := w.remaining
    exports := s.exports.filter fun o =>
      match o.cut.fromSite with
      | none => true
      | some site => w.remaining.any (fun i => i.cut.fromSite == site) ||
          !(w.bindings.any fun b => b.offered == o) }

def LinkWitness.flattenBag [DecidableEq ABI] [DecidableEq Effect] {B R : Type}
    (w : LinkWitness s policy) (bag : Bag s B R) : Bag w.flatten B R :=
  ⟨bag.body, bag.residual⟩

/-- Link relations range over admissible witnesses with the input boundary still
visible. Flatten relations fix both interfaces and retain those witnesses. -/
abbrev LinkRel (s : Shape ABI Effect) (policy : LinkPolicy ABI Effect Place) :=
  Region.Abstract.RawModel (LinkWitness s policy)

abbrev FlattenRel [DecidableEq ABI] [DecidableEq Effect]
    (s t : Shape ABI Effect) (policy : LinkPolicy ABI Effect Place) :=
  Region.Abstract.RawModel { w : LinkWitness s policy // w.flatten = t }

inductive Transfer where
  | internal (site : Nat) (target : FunctionId)
  | openPort (name : String)
  | returned
  deriving DecidableEq, Repr

def Shape.Allows (s : Shape ABI Effect) (caller : FunctionId) : Transfer → Prop
  | .internal site target => ⟨caller, site, target⟩ ∈ s.wires
  | .openPort name => ∃ i ∈ s.imports, i.cut.name = name ∧ i.cut.fromSite.1 = caller
  | .returned => caller ∈ s.members

instance [DecidableEq ABI] [DecidableEq Effect] (s : Shape ABI Effect)
    (caller : FunctionId) (move : Transfer) : Decidable (s.Allows caller move) := by
  cases move <;> unfold Shape.Allows <;> infer_instance

/-- This changes the boundary decision only. Real calls additionally need
an ABI-correct state handoff justified by a semantics adapter. -/
def LinkWitness.dispatch (w : LinkWitness s policy) : Transfer → Transfer
  | .openPort name =>
    match w.resolve name with
    | some b => .internal b.wire.site b.wire.target
    | none => .openPort name
  | transfer => transfer

abbrev Step (State Effect : Type) :=
  FunctionId → State → List Effect → Transfer → State → Prop

/-- A target witness can certify the allowed interface at every step. -/
def Step.Within {State : Type} (s : Shape ABI Effect) (step : Step State Effect) :
    Step State Effect :=
  fun f before trace move after => step f before trace move after ∧ s.Allows f move

def LinkWitness.wiredStep {State : Type} (w : LinkWitness s policy)
    (step : Step State Effect) : Step State Effect :=
  fun f before trace move after =>
    ∃ original, step f before trace original after ∧ w.dispatch original = move

def Bag.step {B R State : Type} (bag : Bag s B R)
    (bodyStep : B → State → List Effect → Transfer → State → Prop) : Step State Effect :=
  fun f before trace exit after => ∃ member : f ∈ s.members,
    bodyStep (bag.body ⟨f, member⟩) before trace exit after

/-- A finite run to the first open port (`some name`) or return (`none`).
Internal steps hand off a state. A stack, continuation or relational
memory invariant belongs to the chosen State and local step model. -/
inductive Run {State : Type} (step : Step State Effect) :
    FunctionId → State → List Effect → Option String → State → Prop where
  | returned {f before trace after} (localStep : step f before trace .returned after) :
      Run step f before trace none after
  | openPort {f before trace name after} (localStep : step f before trace (.openPort name) after) :
      Run step f before trace (some name) after
  | internal {f before first site target middle rest port after}
      (localStep : step f before first (.internal site target) middle)
      (tail : Run step target middle rest port after) :
      Run step f before (first ++ rest) port after

structure Renaming where
  function : FunctionId → FunctionId
  importName : String → String

def Renaming.wire (r : Renaming) (w : Wire) : Wire :=
  ⟨r.function w.caller, w.site, r.function w.target⟩

def Renaming.importPort (r : Renaming) (i : Import ABI Effect) : Import ABI Effect :=
  { i with cut := ⟨r.importName i.cut.name, (r.function i.cut.fromSite.1, i.cut.fromSite.2),
    i.cut.target.map r.function⟩ }

def Renaming.exportPort (r : Renaming) (o : Export ABI Effect) : Export ABI Effect :=
  { o with cut := ⟨o.cut.name, r.function o.cut.target,
    o.cut.fromSite.map (fun (f, site) => (r.function f, site))⟩ }

def Renaming.transfer (r : Renaming) : Transfer → Transfer
  | .internal site target => .internal site (r.function target)
  | .openPort name => .openPort (r.importName name)
  | .returned => .returned

/-- Forward interface preservation. A client can require a bijection for a
translation profile that preserves exact inventories. -/
structure Matching (source target : Shape ABI Effect) where
  rename : Renaming
  members : ∀ f ∈ source.members, rename.function f ∈ target.members
  wires : ∀ w ∈ source.wires, rename.wire w ∈ target.wires
  imports : ∀ i ∈ source.imports, rename.importPort i ∈ target.imports
  exports : ∀ o ∈ source.exports, rename.exportPort o ∈ target.exports
  effects : ∀ e ∈ source.effects, e ∈ target.effects

def Renaming.shape (r : Renaming) (source : Shape ABI Effect) : Shape ABI Effect where
  members := source.members.map r.function
  wires := source.wires.map r.wire
  imports := source.imports.map r.importPort
  exports := source.exports.map r.exportPort
  effects := source.effects

def Renaming.matchShape (r : Renaming) (source : Shape ABI Effect) :
    Matching source (r.shape source) where
  rename := r
  members _ h := List.mem_map_of_mem h
  wires _ h := List.mem_map_of_mem h
  imports _ h := List.mem_map_of_mem h
  exports _ h := List.mem_map_of_mem h
  effects _ h := h

/-- The open observation has an actual matching named import and contract. -/
def Matching.Boundary (m : Matching s t) : Option String → Prop
  | none => True
  | some name =>
    ∃ i ∈ s.imports, i.cut.name = name ∧ m.rename.importPort i ∈ t.imports

/-- The same simulation invariant is threaded through internal handoffs.
Local results quantify over all admitted source steps and related target states. -/
structure Validation {Src Dst : Type} (m : Matching s t)
    (source : Step Src Effect) (target : Step Dst Effect)
    (reachable : FunctionId → Src → Prop) (related : Src → Dst → Prop) : Prop where
  covered : ∀ {f before trace move after}, reachable f before →
    source f before trace move after → s.Allows f move ∧ ∀ e ∈ trace, e ∈ s.effects
  handoff : ∀ {f before trace site callee after}, reachable f before →
    source f before trace (.internal site callee) after → reachable callee after
  pointwise : ∀ {f before other trace move after}, reachable f before → related before other →
    source f before trace move after →
    ∃ finish, target (m.rename.function f) other trace (m.rename.transfer move) finish ∧
      related after finish

end Silmaril.Semantics.FunctionBag
