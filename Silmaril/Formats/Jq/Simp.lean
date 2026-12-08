module

public import Silmaril.Formats.Jq.Defs
public meta import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# Extensible simplification attribute for `Silmaril.Formats.Jq`

Registers `@[jq_eval]`, an opt-in simp set used by the kernel-checked `jq_eval`
tactic (`Silmaril.Formats.Jq.Tactic`). Downstream modules, custom `JsonCarrier`
instances, and cached evaluation theorems may register rewrite equations with
`@[jq_eval]` or `attribute [jq_eval]`.

A Silmaril addition.
-/

public meta section

/-- Opt-in simplification rules for kernel-checked `jq` evaluation (`jq_eval`). -/
register_simp_attr jq_eval

end
