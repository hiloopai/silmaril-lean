module

public import Silmaril.SSA.KrishnaswamiSharedRuns.Conc.MetaRules.Defs
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaRules.Thms

/- Neel Krishnaswami, ssa-v2, lean/SSA/Generic/Calculus/Conc/MetaRules.lean,
   revision 014e1d3abdbd796da37553646f2c993516745ff8.
   See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/krishnaswami-shared-runs.md. -/

/-! Use `SSA.RunOrder.Ref.CDerOn.mono` with `fun _ _ h => h.1`
to include a `NoDetRo` derivation in `NoDet`. -/
