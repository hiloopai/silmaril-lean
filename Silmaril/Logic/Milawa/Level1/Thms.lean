module

public import Silmaril.Logic.Milawa.Level1.Defs
import Silmaril.Proofs.Logic.Milawa.Level1

public section

namespace Silmaril.Milawa

universe u v

theorem Level1.accepts_iff {ctx : Context} {appeal : Level1.Appeal} {f : Formula} :
    Level1.level.Accepts ctx appeal f ↔ appeal.checkTree ctx = true ∧ appeal.claim = f := by
  by_cases checked : appeal.checkTree ctx = true <;> simp [Level.Accepts, Level1.level, checked]

/-- An accepted Level 1 appeal establishes contextual syntactic derivability. -/
theorem Level1.level_contract : Level1.level.Contract :=
  Proofs.level_contract

/-- Every contextual Level 1 derivation has a checked appeal witness. -/
theorem Level1.derives_witness {ctx : Context} {f : Formula} (derivation : Level1.Derives ctx f) :
    ∃ appeal, Level1.level.Accepts ctx appeal f :=
  Proofs.derives_witness derivation

theorem Level1.derives_iff_checked {ctx : Context} {f : Formula} :
    Level1.Derives ctx f ↔ ∃ appeal, Level1.level.Accepts ctx appeal f :=
  ⟨Level1.derives_witness, fun ⟨_, accepts⟩ => Level1.level_contract accepts⟩

theorem Level1.derives_wellFormed {ctx : Context} {f : Formula} (derivation : Level1.Derives ctx f) :
    f.wellFormed ctx.hasArity = true :=
  Proofs.derives_wellFormed derivation

/-- Syntactic derivability implies validity in every compatible model of the context. -/
theorem Level1.derives_sound {ctx : Context} {interpret : Interpretation} {f : Formula}
    (compatible : Level1.Compatible interpret) (satisfies : ctx.Satisfies interpret)
    (derivation : Level1.Derives ctx f) : f.Valid interpret :=
  Proofs.derives_sound compatible satisfies derivation

/-- An upper checker inherits the contextual Level 1 contract by supplying
checked lower-level witnesses. -/
theorem Level.Refines.contract {Input : Type u} {Lower : Type v}
    {upper : Level Input} {lower : Level Lower}
    (refinement : upper.Refines lower) (lowerContract : lower.Contract) : upper.Contract :=
  Proofs.refines_contract refinement lowerContract

theorem Level.Contract.sound {Input : Type u} {level : Level Input} {ctx : Context}
    {input : Input} {f : Formula} {interpret : Interpretation}
    (contract : level.Contract) (accepted : level.Accepts ctx input f)
    (compatible : Level1.Compatible interpret) (satisfies : ctx.Satisfies interpret) :
    f.Valid interpret :=
  Level1.derives_sound compatible satisfies (contract accepted)

theorem Level1.check_sound {ctx : Context} {appeal : Level1.Appeal} {f : Formula}
    {interpret : Interpretation} (accepted : Level1.level.Accepts ctx appeal f)
    (compatible : Level1.Compatible interpret) (satisfies : ctx.Satisfies interpret) :
    f.Valid interpret :=
  Level1.level_contract.sound accepted compatible satisfies

end Silmaril.Milawa
