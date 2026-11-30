module

public import Mathlib.Logic.Relation

@[expose] public section

namespace Silmaril.Semantics.CallComponent

variable {Node Site Kind Part : Type}

/-- The caller, site and call kind survive projection to a component. -/
structure Origin (Node Site Kind : Type) where
  caller : Node
  site : Site
  kind : Kind
  deriving DecidableEq, Repr

abbrev Origin.key (origin : Origin Node Site Kind) : Node × Site :=
  (origin.caller, origin.site)

/-- An open site may have listed targets as well as further, unknown targets. -/
structure CallSite (Node Site Kind : Type) where
  origin : Origin Node Site Kind
  targets : List Node
  openTargets : Bool
  deriving Repr

structure Event (Node Site Kind : Type) where
  origin : Origin Node Site Kind
  target : Node
  deriving Repr

/-- A projection of a graph document at a fixed model and scope. Targets outside
the node inventory can occur at outbound calls. Callers belong to the inventory. -/
structure Graph (Node Site Kind : Type) where
  nodes : List Node
  sites : List (CallSite Node Site Kind)
  deriving Repr

def CallSite.Admits (row : CallSite Node Site Kind) (target : Node) : Prop :=
  target ∈ row.targets ∨ row.openTargets = true

instance [DecidableEq Node] (row : CallSite Node Site Kind) (target : Node) :
    Decidable (row.Admits target) := inferInstanceAs (Decidable (_ ∨ _))

def Graph.Valid (g : Graph Node Site Kind) : Prop :=
  g.nodes.Nodup ∧ (g.sites.map (·.origin.key)).Nodup ∧
  ∀ row ∈ g.sites, row.origin.caller ∈ g.nodes

instance [DecidableEq Node] [DecidableEq Site] (g : Graph Node Site Kind) :
    Decidable g.Valid := by unfold Graph.Valid; infer_instance

def Graph.Admits (g : Graph Node Site Kind) (e : Event Node Site Kind) : Prop :=
  ∃ row ∈ g.sites, row.origin = e.origin ∧ row.Admits e.target

instance [DecidableEq Node] [DecidableEq Site] [DecidableEq Kind] (g : Graph Node Site Kind)
    (e : Event Node Site Kind) : Decidable (g.Admits e) := by
  unfold Graph.Admits
  infer_instance

/-- The adjacency view on the graph's node inventory. Open sites contribute
every in-inventory target, including the caller itself. -/
def Graph.Potential (g : Graph Node Site Kind) (src dst : Node) : Prop :=
  src ∈ g.nodes ∧ dst ∈ g.nodes ∧ ∃ row ∈ g.sites, row.origin.caller = src ∧ row.Admits dst

/-- An offered entry (export). A missing origin denotes entry from the
environment; a present origin names an incoming graph call site. -/
structure Entry (Node Site : Type) where
  name : String
  target : Node
  fromSite : Option (Node × Site)
  deriving DecidableEq, Repr

/-- A required outgoing call (import). An absent target represents the open
obligation of the source site. It is distinct from any listed target. -/
structure Import (Node Site : Type) where
  name : String
  fromSite : Node × Site
  target : Option Node
  deriving DecidableEq, Repr

structure Component (Node Site : Type) where
  members : List Node
  entries : List (Entry Node Site)
  imports : List (Import Node Site)
  deriving Repr

def Component.HasEntry (c : Component Node Site) (src : Option (Node × Site))
    (target : Node) : Prop :=
  ∃ port ∈ c.entries, port.fromSite = src ∧ port.target = target

instance [DecidableEq Node] [DecidableEq Site] (c : Component Node Site)
    (src : Option (Node × Site)) (target : Node) : Decidable (c.HasEntry src target) := by
  unfold Component.HasEntry
  infer_instance

def Component.HasImport (c : Component Node Site) (src : Node × Site)
    (target : Option Node) : Prop :=
  ∃ port ∈ c.imports, port.fromSite = src ∧ port.target = target

instance [DecidableEq Node] [DecidableEq Site] (c : Component Node Site)
    (src : Node × Site) (target : Option Node) : Decidable (c.HasImport src target) := by
  unfold Component.HasImport
  infer_instance

/-- Site-indexed induced subgraph. Retaining admission preserves the
contribution of open sites to the internal relation. -/
def Component.Internal (c : Component Node Site) (g : Graph Node Site Kind)
    (e : Event Node Site Kind) : Prop :=
  e.origin.caller ∈ c.members ∧ e.target ∈ c.members ∧ g.Admits e

/-- Induced adjacency for structural analyses. -/
def Component.Potential (c : Component Node Site) (g : Graph Node Site Kind)
    (src dst : Node) : Prop :=
  src ∈ c.members ∧ dst ∈ c.members ∧ g.Potential src dst

/-- A crossing event is discharged by an exact named import or by the open
import of the same site. The row still witnesses the actual call kind. -/
def Component.Outgoing (c : Component Node Site) (g : Graph Node Site Kind)
    (e : Event Node Site Kind) : Prop :=
  e.origin.caller ∈ c.members ∧ e.target ∉ c.members ∧
  ∃ row ∈ g.sites, row.origin = e.origin ∧
    ((e.target ∈ row.targets ∧ c.HasImport row.origin.key (some e.target)) ∨
     (e.target ∉ row.targets ∧ row.openTargets = true ∧ c.HasImport row.origin.key none))

/-- Named ports describe exactly the observed cut, with optional ambient
entries. Coverage quantifies over all member targets of every outside open
site and independently requires an open import for each inside open site. -/
def Component.Valid (c : Component Node Site) (g : Graph Node Site Kind) : Prop :=
  c.members.Nodup ∧ (∀ n ∈ c.members, n ∈ g.nodes) ∧
  (c.entries.map (·.name)).Nodup ∧ (c.imports.map (·.name)).Nodup ∧
  (∀ port ∈ c.entries, port.target ∈ c.members ∧
    ∀ src ∈ port.fromSite.toList, src.1 ∉ c.members ∧
      ∃ row ∈ g.sites, row.origin.key = src ∧ row.Admits port.target) ∧
  (∀ port ∈ c.imports, port.fromSite.1 ∈ c.members ∧
    ∃ row ∈ g.sites, row.origin.key = port.fromSite ∧
      (port.target = none → row.openTargets = true) ∧
      (∀ dst ∈ port.target.toList, dst ∉ c.members ∧ dst ∈ row.targets)) ∧
  (∀ row ∈ g.sites, row.origin.caller ∉ c.members →
    ∀ dst ∈ c.members, row.Admits dst → c.HasEntry (some row.origin.key) dst) ∧
  (∀ row ∈ g.sites, row.origin.caller ∈ c.members →
    (∀ dst ∈ row.targets, dst ∉ c.members → c.HasImport row.origin.key (some dst)) ∧
    (row.openTargets = true → c.HasImport row.origin.key none))

set_option synthInstance.maxSize 512 in
instance [DecidableEq Node] [DecidableEq Site] (g : Graph Node Site Kind) (c : Component Node Site) :
    Decidable (c.Valid g) := by unfold Component.Valid; infer_instance

def Component.OpenImports (c : Component Node Site) (g : Graph Node Site Kind) : Prop :=
  ∀ row ∈ g.sites, row.origin.caller ∈ c.members → row.openTargets = true →
    c.HasImport row.origin.key none

/-- Every inventoried node belongs to exactly its assigned component.
This is an assembly hypothesis independent of a single component's cut. -/
def Partition (g : Graph Node Site Kind) (parts : Part → Component Node Site)
    (owner : Node → Part) : Prop :=
  ∀ n p, n ∈ (parts p).members ↔ n ∈ g.nodes ∧ owner n = p

/-- No positive-length path returns to its start. -/
def Acyclic (edge : Node → Node → Prop) : Prop :=
  ∀ n, ¬ Relation.TransGen edge n n

/-- Strongly connected components are the classes of mutual reachability.
Reflexivity includes an isolated vertex as a singleton SCC. -/
def scc (edge : Node → Node → Prop) : Setoid Node where
  r src dst := Relation.ReflTransGen edge src dst ∧ Relation.ReflTransGen edge dst src
  iseqv := ⟨fun _ => ⟨.refl, .refl⟩, fun h => ⟨h.2, h.1⟩,
    fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩

/-- Condensation contracts each SCC and drops edges within the same class. -/
def condensation (edge : Node → Node → Prop) (src dst : Quotient (scc edge)) : Prop :=
  src ≠ dst ∧ ∃ a b, Quotient.mk _ a = src ∧ Quotient.mk _ b = dst ∧ edge a b

/-- Strict rank on every supplied edge. Requiring a permutation of the node
inventory covers isolated nodes and rules out invented vertices. -/
def IsTopoOrder [DecidableEq Node] (nodes : List Node) (edges : List (Node × Node))
    (order : List Node) : Prop :=
  nodes.Nodup ∧ order.Nodup ∧ (∀ n ∈ nodes, n ∈ order) ∧ (∀ n ∈ order, n ∈ nodes) ∧
  ∀ edge ∈ edges, edge.1 ∈ order ∧ edge.2 ∈ order ∧ order.idxOf edge.1 < order.idxOf edge.2

instance [DecidableEq Node] (nodes edges order) : Decidable (IsTopoOrder (Node := Node) nodes edges order) := by
  unfold IsTopoOrder
  infer_instance

def checkTopo [DecidableEq Node] (nodes : List Node) (edges : List (Node × Node))
    (order : List Node) : Bool :=
  decide (IsTopoOrder nodes edges order)

def Graph.potentialEdges [DecidableEq Node] (g : Graph Node Site Kind) : List (Node × Node) :=
  g.sites.flatMap fun row =>
    if row.origin.caller ∈ g.nodes then
      (g.nodes.filter fun dst => decide (row.Admits dst)).map (row.origin.caller, ·)
    else []

def Graph.checkTopo [DecidableEq Node] (g : Graph Node Site Kind) (order : List Node) : Bool :=
  CallComponent.checkTopo g.nodes g.potentialEdges order

end Silmaril.Semantics.CallComponent
