module

public import Silmaril.Logic.Milawa.Level4.NegativeTerm.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.NegativeTerm

public section

namespace Silmaril.Milawa.Level4.NegativeTerm

open AuxSplit (notTerm)
open Formula (pequal)

theorem sourceOk_iff (ctx : Context) (method : String) (claim : Formula)
    (premises : List Formula) (extrasNil : Bool) :
    sourceOk ctx method claim premises extrasNil = true ↔ SourceGuard ctx method claim premises extrasNil :=
  Proofs.sourceOk_iff ctx method claim premises extrasNil

/-- A recognized negative term supplies the arity and syntax checks for its operand. -/
theorem negativeGuts_wellFormed {ctx : Context} {lhs a : Term} (found : negativeGuts lhs = some a)
    (wf : lhs.wellFormed ctx.hasArity (fun _ => true) = true) :
    a.wellFormed ctx.hasArity (fun _ => true) = true :=
  Proofs.negativeGuts_wellFormed found wf

/-- Derive the source normalization equation from a recognized, arity-checked term. -/
theorem standardize {ctx : Context} {lhs a : Term} (facts : Wrapper.Facts ctx)
    (found : negativeGuts lhs = some a) (wf : lhs.wellFormed ctx.hasArity (fun _ => true) = true) :
    Level1.Derives ctx (pequal lhs (notTerm a)) :=
  Proofs.standardize facts found wf

/-- Normalize two recognized negations, preserving both NOT calls. -/
theorem standardizeDouble {ctx : Context} {lhs inner a : Term} (facts : Wrapper.Facts ctx)
    (outer : negativeGuts lhs = some inner) (nested : negativeGuts inner = some a)
    (wf : lhs.wellFormed ctx.hasArity (fun _ => true) = true) :
    Level1.Derives ctx (pequal lhs (notTerm (notTerm a))) :=
  Proofs.standardizeDouble facts outer nested wf

theorem derives {ctx : Context} {method : String} {claim : Formula}
    {premises : List Formula} {extrasNil : Bool} (facts : Wrapper.Facts ctx)
    (checked : sourceOk ctx method claim premises extrasNil = true) : Level1.Derives ctx claim :=
  Proofs.derives facts checked

theorem witness {ctx : Context} {method : String} {claim : Formula}
    {premises : List Formula} {extrasNil : Bool} (facts : Wrapper.Facts ctx)
    (checked : sourceOk ctx method claim premises extrasNil = true) :
    ∃ appeal, Level1.level.Accepts ctx appeal claim :=
  Level1.derives_witness (derives facts checked)

end Silmaril.Milawa.Level4.NegativeTerm
