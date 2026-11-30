module

public import Silmaril.Semantics.CallComponent.Defs
import Silmaril.Proofs.Semantics.CallComponent.Basic
import Silmaril.Proofs.Semantics.CallComponent.Topology

public section

namespace Silmaril.Semantics.CallComponent

variable {Node Site Kind Part : Type} {g : Graph Node Site Kind} {c : Component Node Site}
  {e : Event Node Site Kind} {parts : Part → Component Node Site} {owner : Node → Part}

/-- Every admitted outside-to-inside call has an entry naming the source site. -/
theorem incoming (valid : c.Valid g) (event : g.Admits e)
    (outside : e.origin.caller ∉ c.members) (inside : e.target ∈ c.members) :
    c.HasEntry (some e.origin.key) e.target :=
  Proofs.incoming valid event outside inside

/-- Every admitted inside-to-outside call uses a named import of its source site. -/
theorem outgoing (valid : c.Valid g) (event : g.Admits e)
    (inside : e.origin.caller ∈ c.members) (outside : e.target ∉ c.members) :
    c.Outgoing g e :=
  Proofs.outgoing valid event inside outside

theorem outgoing_admitted (h : c.Outgoing g e) : g.Admits e :=
  Proofs.outgoing_admitted h

/-- Even an open site that has yet to emit an event requires an open import. -/
theorem open_imports (valid : c.Valid g) : c.OpenImports g :=
  Proofs.open_imports valid

/-- Assembly retains each open site as an import obligation of its owner. -/
theorem lift_open_imports (partition : Partition g parts owner) (graphValid : g.Valid)
    (valid : ∀ p, (parts p).Valid g) :
    ∀ row ∈ g.sites, row.openTargets = true →
      (parts (owner row.origin.caller)).HasImport row.origin.key none :=
  Proofs.lift_open_imports partition graphValid valid

/-- Local admission and outgoing obligations cover every actual call whose caller
is inventoried. An inventoried destination across the cut also has a named
entry in its distinct owning component. -/
theorem lift_events (partition : Partition g parts owner) (valid : ∀ p, (parts p).Valid g)
    (actual : Event Node Site Kind → Prop)
    (callers : ∀ e, actual e → e.origin.caller ∈ g.nodes)
    (localEvents : ∀ p e, actual e → e.origin.caller ∈ (parts p).members →
      e.target ∈ (parts p).members → g.Admits e)
    (crossing : ∀ p e, actual e → e.origin.caller ∈ (parts p).members →
      e.target ∉ (parts p).members → (parts p).Outgoing g e) :
    ∀ e, actual e → g.Admits e ∧
      ((parts (owner e.origin.caller)).Internal g e ∨
        ((parts (owner e.origin.caller)).Outgoing g e ∧ (e.target ∈ g.nodes →
          owner e.target ≠ owner e.origin.caller ∧
          (parts (owner e.target)).HasEntry (some e.origin.key) e.target))) :=
  Proofs.lift_events partition valid actual callers localEvents crossing

/-- Local and crossing preservation imply an invariant along any finite sequence
of call steps, including repeated visits to a component. -/
theorem invariant_along_calls {State : Type} (invariant : State → Prop)
    (step : State → Event Node Site Kind → State → Prop)
    (classify : ∀ before e after, step before e after →
      (parts (owner e.origin.caller)).Internal g e ∨ (parts (owner e.origin.caller)).Outgoing g e)
    (localEvents : ∀ before e after, step before e after →
      (parts (owner e.origin.caller)).Internal g e → invariant before → invariant after)
    (crossing : ∀ before e after, step before e after →
      (parts (owner e.origin.caller)).Outgoing g e → invariant before → invariant after)
    {before after : State}
    (path : Relation.ReflTransGen (fun src dst => ∃ e, step src e dst) before after)
    (initial : invariant before) : invariant after :=
  Proofs.invariant_along_calls invariant step classify localEvents crossing path initial

/-- The Boolean checker reflects a topological order and rules out positive cycles
in the supplied edge relation. -/
theorem checkTopo_sound [DecidableEq Node] {nodes order : List Node}
    {edges : List (Node × Node)} (checked : checkTopo nodes edges order = true) :
    IsTopoOrder nodes edges order ∧ Acyclic (fun src dst => (src, dst) ∈ edges) :=
  Proofs.checkTopo_sound checked

/-- The executable adjacency contains all and only potential edges on the inventory. -/
theorem mem_potentialEdges [DecidableEq Node] (g : Graph Node Site Kind) (src dst : Node) :
    (src, dst) ∈ g.potentialEdges ↔ g.Potential src dst :=
  Proofs.mem_potentialEdges g src dst

/-- Check a topological order against potential adjacency, including open targets. -/
theorem graph_checkTopo_sound [DecidableEq Node] {g : Graph Node Site Kind} {order : List Node}
    (checked : g.checkTopo order = true) : Acyclic g.Potential :=
  Proofs.graph_checkTopo_sound checked

/-- Contracting the exact SCC classes yields an acyclic relation. -/
theorem condensation_acyclic (edge : Node → Node → Prop) : Acyclic (condensation edge) :=
  Proofs.condensation_acyclic edge

/-- In an acyclic relation, every SCC is a singleton. -/
theorem same_scc_iff_eq_of_acyclic {edge : Node → Node → Prop} (dag : Acyclic edge)
    {a b : Node} : Quotient.mk (scc edge) a = Quotient.mk (scc edge) b ↔ a = b :=
  Proofs.same_scc_iff_eq_of_acyclic dag

/-- An open site can call its own caller under the unconstrained bound. -/
theorem open_site_self_loop {row : CallSite Node Site Kind} (listed : row ∈ g.sites)
    (caller : row.origin.caller ∈ g.nodes) (opened : row.openTargets = true) :
    g.Potential row.origin.caller row.origin.caller :=
  ⟨caller, caller, row, listed, rfl, .inr opened⟩

end Silmaril.Semantics.CallComponent
