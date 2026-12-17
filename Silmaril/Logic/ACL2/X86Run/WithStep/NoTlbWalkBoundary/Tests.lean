module

import Silmaril.Logic.ACL2.X86Run.WithStep.NoTlbWalkBoundary.Thms
import Silmaril.Logic.ACL2.X86Run.Status.AppView.Thms
import Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Thms
import Silmaril.Logic.ACL2.Standard.Pure.Thms
import Silmaril.Logic.ACL2.Standard.IntegerBits.Thms
import Silmaril.Logic.ACL2.Standard.BitSelection.Thms

namespace Silmaril.Logic.ACL2.X86Run.WithStep.NoTlbWalkBoundary

open Standard Object

example : Source.observations.all (fun (linear, wp, smep, smap, ac, nxe, supervisor, access, cpl,
    state, membership, cr3, flag, physical, result) =>
    let walk : Walk := fun args => ofList [flag, physical, ofList (List.ofFn args)]
    decide (dispatch (fun _ _ => membership) (fun _ _ => cr3) walk
      ![linear, wp, smep, smap, ac, nxe, supervisor, access, cpl, state] = result)) = true := by
  decide +kernel

#print axioms cr3Fix_equation
#print axioms pdb_equation
#print axioms dispatch_equation
#print axioms Status.AppView.appView_equation
#print axioms Standard.Pure.mvNth_native
#print axioms Standard.Object.ash_eq
#print axioms Standard.Object.partSelectWidthLow_source
#print axioms TranslationKeyInputs.address_equation

end Silmaril.Logic.ACL2.X86Run.WithStep.NoTlbWalkBoundary
