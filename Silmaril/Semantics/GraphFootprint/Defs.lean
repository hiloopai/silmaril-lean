module

public import Silmaril.Semantics.Footprint.Thms
public import Silmaril.Semantics.Linking.Relational.Thms
public import Silmaril.Semantics.CallComponent.Defs
public import Silmaril.Semantics.Region.Tree.CFG.Defs

/-! Named graph cuts as footprint rows. A directed binding takes a requirement
from the left graph and an export from the right. The graph supplies the
endpoint-to-edge map and the lifetime of the selected export. -/

@[expose] public section
namespace Silmaril.Semantics.GraphFootprint

open Footprint (Rows Keys ResolutionPolicy)
open Linking.Relational (BinaryLink)

abbrev Binding (Requirement Export : Type*) := Requirement × Export

structure Ports (Definition Requirement Export Wire : Type*) where
  definitionKey : Definition → String
  requirementKey : Requirement → String
  exportKey : Export → String
  requirementName : Requirement → String
  accepts : Binding Requirement Export → Prop
  edges : Binding Requirement Export → List Wire
  /-- The selected export can be hidden after seeing the remaining imports. -/
  hideExport : List Requirement → Export → Bool

section

variable {Member Definition Requirement Export Wire Resource : Type*}
local notation "View" => Rows Member Definition Requirement Export Wire Resource
local notation "Profile" => Ports Definition Requirement Export Wire
local notation "Plan" => List (Binding Requirement Export)

def Ports.keys (ports : Profile) (view : View) : Keys String :=
  view.keys ports.definitionKey ports.requirementKey ports.exportKey

/-- A requirement name identifies the endpoint even when several ports share
a resolution key. Export selection compares the full advertised row. -/
def Ports.consumed (ports : Profile) (bindings : Plan) (port : Requirement) : Bool :=
  bindings.any fun b => ports.requirementName b.1 == ports.requirementName port

def Ports.remaining (ports : Profile) (view : View) (bindings : Plan) : List Requirement :=
  view.requirements.filter fun port => !ports.consumed bindings port

def Ports.apply [DecidableEq Export] (ports : Profile) (view : View) (bindings : Plan) : View :=
  let remaining := ports.remaining view bindings
  { view with
    requirements := remaining
    exports := view.exports.filter fun port =>
      !(ports.hideExport remaining port && bindings.any fun b => decide (b.2 = port))
    wires := view.wires ++ bindings.flatMap ports.edges }

variable [DecidableEq Member] [DecidableEq Definition] [DecidableEq Requirement]
  [DecidableEq Export] [DecidableEq Wire] [DecidableEq Resource]

/-- The same profile checks both operands, their joined declarations and the
resulting cut. A selected binding records actual rows as well as a shared key. -/
structure Witness (ports : Profile) (valid : View → Prop) (left right : View) where
  joined : Rows.Join valid left right
  bindings : Plan
  names : (joined.view.requirements.map ports.requirementName).Nodup
  singleUse : (bindings.map fun b => ports.requirementName b.1).Nodup
  selects : ∀ b ∈ bindings, b.1 ∈ left.requirements ∧ b.2 ∈ right.exports ∧
    ports.requirementKey b.1 = ports.exportKey b.2 ∧ ports.accepts b
  checked : valid (ports.apply joined.view bindings)

variable {ports : Ports Definition Requirement Export Wire}
  {valid : Rows Member Definition Requirement Export Wire Resource → Prop}
  {left right : Rows Member Definition Requirement Export Wire Resource}

def Witness.output (w : Witness ports valid left right) : View :=
  ports.apply w.joined.view w.bindings

/-- Link row topology with an application-supplied role, phase and receipt policy.
The same receipt identifies the selected endpoints and generates installed edges. -/
def link {Role Phase : Type*} (ports : Profile) (valid : View → Prop)
    (policy : ResolutionPolicy String Role Phase (Binding Requirement Export))
    (phase : Phase) (consumer provider : Role) : BinaryLink View :=
  Linking.Relational.ofWitnesses
    (fun left right => {w : Witness ports valid left right |
      ∀ b ∈ w.bindings, policy.roles phase consumer provider ∧
        policy.permits phase consumer provider (ports.requirementKey b.1) b})
    (fun _ _ w => Witness.output w)

/-- Observe graph objects through their topology rows. Each carrier can retain
its own payloads or certificate data. -/
def linkOn {Graph : Type*} (observe : Graph → View) (relation : BinaryLink View) : BinaryLink Graph :=
  Linking.Relational.comap relation observe observe observe

end

namespace CFG

structure Entry (Label : Type*) where
  name : String
  key : String
  label : Label
  deriving DecidableEq

/-- One named exit label can have several incoming arcs. They are redirected
from each listed source when the exit is bound. -/
structure Exit (Label : Type*) where
  name : String
  key : String
  label : Label
  sources : List Label
  deriving DecidableEq

abbrev Topology (Label Resource : Type*) :=
  Rows Label (String × Label) (Exit Label) (Entry Label) (Label × Label) Resource

variable {Label Resource : Type*}

def ports : Ports (String × Label) (Exit Label) (Entry Label) (Label × Label) where
  definitionKey := Prod.fst
  requirementKey := Exit.key
  exportKey := Entry.key
  requirementName := Exit.name
  accepts := fun _ => True
  edges := fun (exit, entry) => exit.sources.map (·, entry.label)
  hideExport := fun _ _ => true

def Valid (g : Topology Label Resource) : Prop :=
  g.members.Nodup ∧ (g.requirements.map Exit.name).Nodup ∧ (g.exports.map Entry.name).Nodup ∧
  (∀ d ∈ g.definitions, d.2 ∈ g.members) ∧
  (∀ e ∈ g.wires, e.1 ∈ g.members ∧ e.2 ∈ g.members) ∧
  (∀ p ∈ g.requirements, p.label ∉ g.members ∧ ∀ src ∈ p.sources, src ∈ g.members) ∧
  (∀ p ∈ g.exports, p.label ∈ g.members)

instance [DecidableEq Label] (g : Topology Label Resource) : Decidable (Valid g) := by
  unfold Valid
  infer_instance

/-- Local CFG view at a chosen root. For a named entry choose its declared
label. The topology contains the boundary even if all ingress names are used. -/
def flat (g : Topology Label Resource) (root : Label) : Region.Tree.FlatCFG Label where
  entry := root
  internal := {label | label ∈ g.members}
  exits := {label | ∃ p ∈ g.requirements, p.label = label}
  successors src := {dst | (src, dst) ∈ g.wires ∨
    ∃ p ∈ g.requirements, src ∈ p.sources ∧ p.label = dst}

end CFG

namespace CallGraph

open CallComponent (Entry Import Graph)

abbrev Wire (Node Site : Type) := (Node × Site) × Node

abbrev Topology (Node Site : Type) (Resource : Type*) :=
  Rows Node (String × Node) (Import Node Site) (Entry Node Site) (Wire Node Site) Resource

variable {Node Site Kind : Type} {Resource : Type*}

/-- An exact import may be installed at its declared target and at an entrance
that accepts its site. Open target bounds stay available as residual imports. -/
def ports [DecidableEq Node] [DecidableEq Site] (requirementKey : Import Node Site → String) (exportKey : Entry Node Site → String) :
    Ports (String × Node) (Import Node Site) (Entry Node Site) (Wire Node Site) where
  definitionKey := Prod.fst
  requirementKey := requirementKey
  exportKey := exportKey
  requirementName := Import.name
  accepts := fun (i, e) =>
    i.target = some e.target ∧ (e.fromSite = none ∨ e.fromSite = some i.fromSite)
  edges := fun (i, e) => [(i.fromSite, e.target)]
  hideExport := fun remaining e =>
    match e.fromSite with
    | none => false
    | some site => !(remaining.any fun i => decide (i.fromSite = site))

def Valid (g : Topology Node Site Resource) : Prop :=
  g.members.Nodup ∧ (g.requirements.map Import.name).Nodup ∧
  (g.exports.map Entry.name).Nodup ∧ (∀ d ∈ g.definitions, d.2 ∈ g.members) ∧
  (∀ w ∈ g.wires, w.1.1 ∈ g.members ∧ w.2 ∈ g.members) ∧
  (∀ i ∈ g.requirements, i.fromSite.1 ∈ g.members) ∧
  (∀ e ∈ g.exports, e.target ∈ g.members)

instance [DecidableEq Node] [DecidableEq Site] (g : Topology Node Site Resource) :
    Decidable (Valid g) := by
  unfold Valid
  infer_instance

def installed (g : Topology Node Site Resource) (src dst : Node) : Prop :=
  ∃ site, ((src, site), dst) ∈ g.wires

def entrances (g : Topology Node Site Resource) (target : Node) : Prop :=
  ∃ e ∈ g.exports, e.target = target

/-- Potential calls include the surviving imports. The installed edges are
available separately with their original caller-local sites. -/
def graph [DecidableEq Node] [DecidableEq Site] (g : Topology Node Site Resource)
    (kind : Node × Site → Kind) : Graph Node Site Kind :=
  let sites := (g.wires.map Prod.fst ++ g.requirements.map Import.fromSite).dedup
  ⟨g.members, sites.map fun site =>
    let imports := g.requirements.filter fun i => decide (i.fromSite = site)
    let wires := g.wires.filter fun w => decide (w.1 = site)
    ⟨⟨site.1, site.2, kind site⟩, wires.map Prod.snd ++ imports.filterMap Import.target,
      imports.any fun i => i.target.isNone⟩⟩

end CallGraph
end Silmaril.Semantics.GraphFootprint
