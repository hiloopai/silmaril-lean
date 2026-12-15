module

public import Silmaril.SSA.Krishnaswami.Lex.RulesFix.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/RulesUni.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# uni for where-blocks (ssa.md §2.7, (E3))

`Rgn.uni`: the rule uni of [SSA], from fix-unif.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace Rgn

variable {Γ Δ : Ctx S} {L : Ctx S} {A B : S.Ty}

/-- The where-block with one block `ℓ(x) : {t}`. -/
def Blocks.one (t : Rgn S (A :: Γ) (A :: L)) : Blocks S Γ L [A] :=
  fun _ x => match x with
    | .z => t

end Rgn

end SSA
