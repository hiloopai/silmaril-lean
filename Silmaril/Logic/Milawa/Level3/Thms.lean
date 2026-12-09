module

public import Silmaril.Logic.Milawa.Level3.Checker.Defs
public import Silmaril.Logic.Milawa.Level3.Context.Thms
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level3.Checker

public section

namespace Silmaril.Milawa.Level3

theorem step_iff_source (ctx : Context) (method : Level1.Method) (claim : Formula)
    (premises : List Formula) (extras : Extras) :
    step ctx method claim premises extras = true ↔ SourceStep ctx method claim premises extras :=
  Proofs.step_iff_source ctx method claim premises extras

/-- The outer wrapper checks the supplied context once and verifies the whole tree. -/
theorem accepts_iff_source (ctx : Context) (appeal : Appeal) (claim : Formula) :
    level.Accepts ctx appeal claim ↔
      SourceContext ctx ∧ SourceTree ctx appeal ∧ appeal.claim = claim :=
  Proofs.accepts_iff_source ctx appeal claim

/-- Lower a local Level 3 step, using derivations of the immediate premises in
the same context. The active caller checks those premises recursively. -/
theorem step_derives {ctx : Context} {method : Level1.Method} {claim : Formula}
    {premises : List Formula} {extras : Extras}
    (ready : SourceContext ctx)
    (accepted : step ctx method claim premises extras = true)
    (children : ∀ f ∈ premises, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.source_step_derives ready ((step_iff_source ctx method claim premises extras).mp accepted)
    children

theorem level_contract : level.Contract := Proofs.contract

theorem checked_witness {ctx : Context} {appeal : Appeal} {claim : Formula}
    (accepted : level.Accepts ctx appeal claim) :
    ∃ witness, Level1.level.Accepts ctx witness claim :=
  Level1.derives_witness (level_contract accepted)

/-- A checked Level 3 conclusion holds in every compatible model of its supplied context. -/
theorem check_sound {ctx : Context} {appeal : Appeal} {claim : Formula}
    {interpret : Interpretation} (accepted : level.Accepts ctx appeal claim)
    (compatible : Level1.Compatible interpret) (satisfies : ctx.Satisfies interpret) :
    claim.Valid interpret :=
  level_contract.sound accepted compatible satisfies

end Silmaril.Milawa.Level3
