module

public import Silmaril.Formats.Dasl.CallComponent.Thms
public import Silmaril.Semantics.CallComponent.Thms

namespace Silmaril.Formats.Dasl.CallComponent.Examples

open Silmaril.Semantics.CallComponent

private def recursive : Graph String String String :=
  ⟨["a", "b"], [⟨⟨"a", "forward", "direct"⟩, ["b"], false⟩,
    ⟨⟨"b", "back", "direct"⟩, ["a"], false⟩]⟩

private def graph : Graph String String String where
  nodes := "entry" :: recursive.nodes
  sites := recursive.sites ++
    [ ⟨⟨"entry", "dispatch", "indirect"⟩, ["a"], true⟩
    , ⟨⟨"a", "dynamic", "indirect"⟩, ["b"], true⟩
    , ⟨⟨"b", "logger", "direct"⟩, ["log"], false⟩ ]

private def document : Document where
  graphId := "graph-id"
  componentId := "recursive-pair"
  parentId := some "parent"
  component :=
    ⟨["a", "b"],
      [⟨"public-a", "a", none⟩,
        ⟨"dispatch-a", "a", some ("entry", "dispatch")⟩,
        ⟨"dispatch-b", "b", some ("entry", "dispatch")⟩],
      [⟨"dynamic-callee", ("a", "dynamic"), none⟩,
        ⟨"logging", ("b", "logger"), some "log"⟩]⟩

example : readChecked "graph-id" graph (codec.encode document) = some document :=
  readChecked_encode rfl (by decide) (by decide)

example : (readChecked "another-graph" graph (codec.encode document)).isNone = true := by decide

-- "b" is absent from the outside dispatch site's listed targets.
private def missingIngress : Document :=
  { document with component := { document.component with
      entries := document.component.entries.filter (·.name != "dispatch-b") } }

example : (readChecked "graph-id" graph (codec.encode missingIngress)).isNone = true := by decide

-- Listing only an internal target at "dynamic" still requires its open import.
private def missingOpenImport : Document :=
  { document with component := { document.component with
      imports := document.component.imports.filter (·.name != "dynamic-callee") } }

example : (readChecked "graph-id" graph (codec.encode missingOpenImport)).isNone = true := by decide

private def missingExactImport : Document :=
  { document with component := { document.component with
      imports := document.component.imports.filter (·.name != "logging") } }

example : (readChecked "graph-id" graph (codec.encode missingExactImport)).isNone = true := by decide

-- A bare ambient entry cannot discharge an incoming call from a known site.
private def ambientOnly : Component String String :=
  { document.component with entries := [⟨"public-a", "a", none⟩, ⟨"public-b", "b", none⟩] }

example : ¬ ambientOnly.Valid graph := by decide

private def incomingEvent : Event String String String := ⟨⟨"entry", "dispatch", "indirect"⟩, "b"⟩

example : document.component.HasEntry (some incomingEvent.origin.key) incomingEvent.target :=
  incoming (g := graph) (e := incomingEvent) (by decide) (by decide) (by decide) (by decide)

private def outgoingEvent : Event String String String := ⟨⟨"a", "dynamic", "indirect"⟩, "unlisted"⟩

example : document.component.Outgoing graph outgoingEvent :=
  outgoing (by decide) (by decide) (by decide) (by decide)

example : ¬ Acyclic recursive.Potential := by
  intro dag
  have ab := (mem_potentialEdges recursive "a" "b").mp (by decide)
  have ba := (mem_potentialEdges recursive "b" "a").mp (by decide)
  exact dag "a" (.tail (.single ab) ba)

private def singleton (opened : Bool) : Graph String String String :=
  ⟨["a"], [⟨⟨"a", "dispatch", "indirect"⟩, [], opened⟩]⟩

example : Acyclic (singleton false).Potential := graph_checkTopo_sound (order := ["a"]) (by decide)

example : (singleton true).checkTopo ["a"] = false := by decide

example : Acyclic (fun a b : String => (a, b) ∈ [("a", "b")]) :=
  (checkTopo_sound (nodes := ["a", "b", "isolated"]) (order := ["a", "b", "isolated"]) (by decide)).2

example : checkTopo ["a", "b", "isolated"] [("a", "b")] ["b", "a", "isolated"] = false := by decide
example : checkTopo ["a", "b", "isolated"] [("a", "b")] ["a", "b"] = false := by decide

end Silmaril.Formats.Dasl.CallComponent.Examples
