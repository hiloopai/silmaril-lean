module

public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Calls
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Qualified.Calls

/-! # Realization of dictionary and family calls -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Qualified
open Core Elaboration Expression
variable {g : Store} {D : TypeModel} {F : Fragment} {ns : Namespace} {ps : List String}
    {ws : List (String × Nat)}

/-- A linked continuation cannot retarget an already selected factory. -/
theorem Fits.after {w v : World} {f : Hom (fragment g) w.frag} (h : Fits w f) (e : Extension w v) :
    Fits v (f.comp e.hom) := Proofs.after h e

/-- On every admissible use, the lowered term applies the original head to
the values of the ordered evidence trees. No agreement with a later search
or law of a class method is assumed. -/
theorem realizes (f : Hom (fragment g) F) (M : @Model D F) (δ : TyEnv ps.length)
    (ok : Condition (Form g ns ps ws) F) :
    Realizes M δ (code f) ok (meaning (M.reduct f) δ) := Proofs.realizes f M δ ok

end Silmaril.Logic.Lem.Reconstruction.Language.Qualified
