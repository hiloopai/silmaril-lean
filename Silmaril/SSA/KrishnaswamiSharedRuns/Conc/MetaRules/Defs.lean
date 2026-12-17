module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRules.Thms

/- Neel Krishnaswami, ssa-v2, lean/SSA/Generic/Calculus/Conc/MetaRules.lean,
   revision 014e1d3abdbd796da37553646f2c993516745ff8.
   See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/krishnaswami-shared-runs.md. -/

@[expose] public section

namespace SSA.Ref

/-- Admit all rules except the two effect transfers, deterministic choice, full
uniformity and read-only invariance. Name-preserving uniformity is admitted. -/
def CRuleD16.NoDetRo (c : CRuleD16) : Prop := c.NoDet ∧ c ≠ .roInv

instance : DecidablePred CRuleD16.NoDetRo := fun c =>
  inferInstanceAs (Decidable (c.NoDet ∧ c ≠ .roInv))

end SSA.Ref

namespace SSA.V014e1d3a.Ref.CRule
export _root_.SSA.Ref.CRuleD16 (NoDetRo)
end SSA.V014e1d3a.Ref.CRule
