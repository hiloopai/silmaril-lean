module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Functions.Defs

/-! Mathematical graph helpers from the pinned `TLC` module.

`d :> e == [x \in {d} |-> e]` and
`f @@ g == [x \in (DOMAIN f) \cup (DOMAIN g) |-> IF x \in DOMAIN f THEN f[x] ELSE g[x]]`
are ordinary TLA+ definitions. These are their denotations on tagged graphs,
with arbitrary and possibly infinite domains. They model neither TLC's Java
overrides nor its errors. The module's other operators are tool features or
have no checked denotation here. -/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

universe u

namespace Graph

/-- `d :> e`: the graph with domain `{d}` that maps `d` to `e`. -/
noncomputable def singleton (d e : Value.{u}) : Graph.{u} :=
  ofFn (SetData.enum [d]) fun _ => e

/-- `g @@ h`: the domain is the union of the domains, and the left operand's
output wins at a key in both. The output off both domains is never stored. -/
noncomputable def overlay (g h : Graph.{u}) : Graph.{u} :=
  ofFn (g.domain.union h.domain) fun x => ((g.lookup x).or (h.lookup x)).getD (.set .empty)

end Graph

end Silmaril.Logic.Temporal.TLA.Data.Tagged
