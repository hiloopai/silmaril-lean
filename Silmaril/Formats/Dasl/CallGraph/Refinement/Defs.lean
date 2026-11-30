module

public import Silmaril.Crypto.SHA256
public import Silmaril.Formats.Dasl.CallGraph.Defs

@[expose] public section

namespace Silmaril.Formats.Dasl.CallGraph

/-- A modeled transfer. `none` records an unresolved target. -/
structure Event where
  caller : String
  site : String
  kind : Kind
  target : Option String
  deriving DecidableEq, Repr

def Event.key (event : Event) : String × String := (event.caller, event.site)

def Site.Allows (site : Site) (target : Option String) : Prop :=
  match site.mode with
  | .open => True
  | .finite => match target with
    | some id => id ∈ site.targets
    | none => False

instance (site : Site) (target : Option String) : Decidable (site.Allows target) := by
  rcases site with ⟨_, _, _, mode, _⟩
  cases mode <;> cases target <;> unfold Site.Allows <;> infer_instance

/-- Coverage requires an exact caller, site ID and kind even for an open site. -/
def Graph.Covers (g : Graph) (event : Event) : Prop :=
  ∃ site ∈ g.sites, site.key = event.key ∧ site.kind = event.kind ∧ site.Allows event.target

instance (g : Graph) (event : Event) : Decidable (g.Covers event) :=
  inferInstanceAs (Decidable (∃ site ∈ g.sites, _ ∧ _ ∧ _))

/-- Prefixes contain the model's call events in execution order. The model supplies
the artifact-specific scope and projects each modeled call to its interchange identity. -/
structure CallModel (Call : Type) where
  modelId : String
  scopeId : String
  admits : ByteArray → List Call → Prop
  inScope : ByteArray → Call → Bool
  project : Call → Event

def artifactDigest (bytes : ByteArray) : String :=
  String.ofList ((Crypto.SHA256.digest bytes.data.toList).flatMap fun byte =>
    [Nat.digitChar (byte.toNat / 16), Nat.digitChar (byte.toNat % 16)])

def CallModel.provenance {Call : Type} (model : CallModel Call) (artifact : ByteArray) : Provenance :=
  ⟨artifactDigest artifact, model.modelId, model.scopeId⟩

def CallModel.projectTrace {Call : Type} (model : CallModel Call) (artifact : ByteArray)
    (calls : List Call) : List Event := (calls.filter (model.inScope artifact)).map model.project

/-- Project the calls excluded by the scope, for inspection alongside the covered trace. -/
def CallModel.outsideTrace {Call : Type} (model : CallModel Call) (artifact : ByteArray)
    (calls : List Call) : List Event := (calls.filter fun call => !model.inScope artifact call).map model.project

/-- Every admitted in-scope call has a row and satisfies that row's target policy.
The scope and projection come from the model independently of the graph. -/
structure Refines {Call : Type} (g : Graph) (model : CallModel Call) (artifact : ByteArray) : Prop where
  wf : g.WF
  provenance : g.provenance = model.provenance artifact
  covers : ∀ {calls call}, model.admits artifact calls → call ∈ calls →
    model.inScope artifact call = true → g.Covers (model.project call)

/-- A well-formed graph for the same provenance can add rows and weaken target
policies. Each original row must retain its exact site key and kind. -/
structure Widens (wide narrow : Graph) : Prop where
  wf : wide.WF
  provenance : wide.provenance = narrow.provenance
  contains : ∀ site ∈ narrow.sites, ∃ row ∈ wide.sites,
    row.key = site.key ∧ row.kind = site.kind ∧ ∀ target, site.Allows target → row.Allows target

end Silmaril.Formats.Dasl.CallGraph
