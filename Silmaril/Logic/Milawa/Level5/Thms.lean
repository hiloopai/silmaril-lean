module

public import Silmaril.Logic.Milawa.Level5.Defs
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level5.Checker
import Silmaril.Proofs.Logic.Milawa.Level5.Context

public section

namespace Silmaril.Milawa.Level5

universe u

theorem checkContext_iff {ctx : Context} : checkContext ctx = true ↔ SourceContext ctx := by
  refine ⟨Proofs.admitted, fun h => ?_⟩
  simp only [checkContext, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨h.notArity, h.equalArity⟩, h.iffArity⟩, h.ifArity⟩, h.axioms⟩, h.theorems⟩

theorem accepts_iff {Lower : Type u} {lower : LowerStep Lower} {ctx : Context}
    {appeal : Appeal Lower} {f : Formula} :
    (level lower).Accepts ctx appeal f ↔
      checkContext ctx = true ∧ appeal.checkTree lower ctx = true ∧ appeal.claim = f := by
  by_cases h : checkContext ctx && appeal.checkTree lower ctx = true <;>
    simp_all [Level.Accepts, level, Bool.and_eq_true, and_assoc]

/-- All source-admitted Level 5 branches derive the same conclusion in the
same context as their children. -/
theorem local_derives {Lower : Type u} {ctx : Context} {claim : Formula} {premises : List Formula}
    {r : Rule} {extras : Extras Lower} (ready : SourceContext ctx)
    (checked : localOk ctx claim premises r extras = true)
    (children : ∀ f ∈ premises, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.local_derives ready checked children

theorem step_derives {Lower : Type u} {lower : LowerStep Lower} {ctx : Context}
    {method : Level1.Method} {claim : Formula} {premises : List Formula} {extras : Extras Lower}
    (sound : lower.Sound) (ready : SourceContext ctx)
    (checked : step lower ctx method claim premises extras = true)
    (children : ∀ f ∈ premises, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.step_derives sound ready checked children

theorem level_contract {Lower : Type u} {lower : LowerStep Lower} (sound : lower.Sound) :
    (level lower).Contract :=
  Proofs.level_contract sound

theorem check_sound {Lower : Type u} {lower : LowerStep Lower} {ctx : Context}
    {appeal : Appeal Lower} {f : Formula} {interpret : Interpretation} (sound : lower.Sound)
    (accepted : (level lower).Accepts ctx appeal f) (compatible : Level1.Compatible interpret)
    (satisfies : ctx.Satisfies interpret) : f.Valid interpret :=
  Level.Contract.sound (level_contract sound) accepted compatible satisfies

end Silmaril.Milawa.Level5
