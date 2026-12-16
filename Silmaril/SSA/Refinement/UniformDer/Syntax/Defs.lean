module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaThen.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaLaw.Thms

/-!
# Rule sets for eliminating outer uniformity

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

/-- Keep every rule except unrestricted outer uniformity. -/
def Rules (b : Bool) (c : CRuleD16) : Prop := c ≠ .fixUnif ∨ b = false

/-- Required only on the typings into which we substitute a new stoup. -/
def BodyRules (b : Bool) (c : CRuleD16) : Prop := Rules b c ∧ c ≠ .roInv

end SSA.Designated.Ref.UniformDer
