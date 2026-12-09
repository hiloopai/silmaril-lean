module

public import Silmaril.Logic.Milawa.Level5.Defs
public import Silmaril.Logic.Milawa.Level4.Wrapper.Defs
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level5.Checker
import Silmaril.Proofs.Logic.Milawa.Level5.Wrapper

public section

namespace Silmaril.Milawa.Level5

theorem checkContext_iff {ctx : Context} : checkContext ctx = true ↔ SourceContext ctx :=
  Proofs.checkContext_iff

theorem SourceContext.toLevel4 {ctx : Context} (ready : SourceContext ctx) :
    Level4.SourceContext ctx :=
  Proofs.toLevel4 ready

/-- The predecessor wrapper and the new theorem memberships characterize the
Level 5 wrapper in the original context. -/
theorem checkContext_iff_level4 {ctx : Context} :
    checkContext ctx = true ↔
      Level4.checkContext ctx = true ∧ ∀ f ∈ Source.addedTheorems, f ∈ ctx.theorems :=
  Proofs.checkContext_iff_level4

theorem step_inherited {ctx : Context} {method : Level1.Method} {claim : Formula}
    {premises : List Formula} {extras : Level4.Extras} (fallback : ruleOfMethod method = none) :
    step ctx method claim premises (.inherited extras) =
      Level4.step ctx method claim premises extras := by
  simp [step, fallback]

theorem step_inherited_nil {ctx : Context} {method : Level1.Method} {claim : Formula}
    {premises : List Formula} (fallback : ruleOfMethod method = none) :
    step ctx method claim premises .none = Level4.step ctx method claim premises .none := by
  simp [step, fallback]

theorem accepts_iff {ctx : Context} {appeal : Appeal} {f : Formula} :
    level.Accepts ctx appeal f ↔
      checkContext ctx = true ∧ appeal.checkTree ctx = true ∧ appeal.claim = f := by
  by_cases h : checkContext ctx && appeal.checkTree ctx = true <;>
    simp_all [Level.Accepts, level, Bool.and_eq_true, and_assoc]

/-- An admitted local Level 5 branch derives its conclusion in the same
context as its children. -/
theorem local_derives {ctx : Context} {claim : Formula} {premises : List Formula}
    {r : Rule} {extras : Extras} (ready : SourceContext ctx)
    (checked : localOk ctx claim premises r extras = true)
    (children : ∀ f ∈ premises, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.local_derives ready checked children

theorem step_derives {ctx : Context}
    {method : Level1.Method} {claim : Formula} {premises : List Formula} {extras : Extras}
    (ready : SourceContext ctx) (checked : step ctx method claim premises extras = true)
    (children : ∀ f ∈ premises, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.step_derives ready checked children

theorem level_contract : level.Contract :=
  Proofs.level_contract

theorem checked_witness {ctx : Context} {appeal : Appeal} {f : Formula}
    (accepted : level.Accepts ctx appeal f) : ∃ witness, Level1.level.Accepts ctx witness f :=
  Level1.derives_witness (level_contract accepted)

theorem check_sound {ctx : Context} {appeal : Appeal} {f : Formula}
    {interpret : Interpretation} (accepted : level.Accepts ctx appeal f)
    (compatible : Level1.Compatible interpret) (satisfies : ctx.Satisfies interpret) :
    f.Valid interpret :=
  level_contract.sound accepted compatible satisfies

end Silmaril.Milawa.Level5
