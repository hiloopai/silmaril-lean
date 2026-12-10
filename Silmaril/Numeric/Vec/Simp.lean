module

public meta import Lean.Meta.Tactic.Simp.RegisterCommand

public meta section

/-- Opt-in lane projection rules. Use `simp only [devectorize]`. -/
register_simp_attr devectorize

end
