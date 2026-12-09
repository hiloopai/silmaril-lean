module

public import Silmaril.LogicGraph.Nodes.Automata.Defs

/-! The Maurer word institutions map to the relational machine institution.
Changing the observation type gives a family of comorphisms. -/

silmaril morphism automata.maurer.to_lts := Silmaril.Automata.MaurerInstitution.toLTS
silmaril comorphism automata.maurer.observations := Silmaril.Automata.MaurerInstitution.observations
silmaril corridor automata.maurer.corridor := Silmaril.Automata.MaurerInstitution.corridor
