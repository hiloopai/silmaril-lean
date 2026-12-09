module

public import Silmaril.Formats.Dasl.Query.Defs
public meta import Lean.Meta.Tactic.Simp.RegisterCommand

public meta section

/-- Extensible simplification rules for DASL query proofs. Downstream profiles
may add checked field or index equations with `attribute [dasl_query]`. -/
register_simp_attr dasl_query

end
