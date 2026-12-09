module

public import Silmaril.Logic.Milawa.Level4.Wrapper.Thms
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.CaseSplit

public section

namespace Silmaril.Milawa.Level4.CaseSplit

theorem sourceOk_iff (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) :
    sourceOk method claim premises extrasNil = true ↔ SourceGuard method claim premises extrasNil :=
  Proofs.sourceOk_iff method claim premises extrasNil

/-- Each accepted local case-splitting rule derives its exact claim in the
same context once its source builder obligations and child derivations hold. -/
theorem derives {ctx : Context} {method : String} {claim : Formula}
    {premises : List Formula} {extrasNil : Bool}
    (obligations : Obligations ctx) (localOk : sourceOk method claim premises extrasNil = true)
    (children : ∀ child ∈ premises, Level1.Derives ctx child) : Level1.Derives ctx claim :=
  Proofs.derives obligations localOk children

theorem witness {ctx : Context} {method : String} {claim : Formula}
    {premises : List Formula} {extrasNil : Bool}
    (obligations : Obligations ctx) (localOk : sourceOk method claim premises extrasNil = true)
    (children : ∀ child ∈ premises, Level1.Derives ctx child) :
    ∃ appeal, Level1.level.Accepts ctx appeal claim :=
  Level1.derives_witness (derives obligations localOk children)

/-- The pinned wrapper supplies every context assumption used by the two builders. -/
theorem derives_from_wrapper {ctx : Context} {method : String} {claim : Formula}
    {premises : List Formula} {extrasNil : Bool}
    (wrapper : Wrapper.check ctx = true) (localOk : sourceOk method claim premises extrasNil = true)
    (children : ∀ child ∈ premises, Level1.Derives ctx child) : Level1.Derives ctx claim :=
  derives ((Wrapper.check_iff ctx).mp wrapper).caseSplit localOk children

end Silmaril.Milawa.Level4.CaseSplit
