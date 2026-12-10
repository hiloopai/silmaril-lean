module

public import Silmaril.Logic.ACL2.X86Run.WithStep.NoTlbWalkBoundary.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.NoTlbWalkBoundary

open Standard Object Status

theorem cr3Fix_equation (member ctri : Binary) (walk : Walk) (x : Object) :
    loghead (integer 64) x = eval member ctri walk Source.cr3FixFormals Source.cr3Fix
      (by rfl) (fun _ => x) := rfl

theorem pdb_equation (member ctri : Binary) (walk : Walk) (x : Object) :
    pageDirectoryBase x = eval member ctri walk Source.pdbFormals Source.pdb
      (by rfl) (fun _ => x) := rfl

attribute [local irreducible] appView Object.mvNth Object.ash Rip.logext Object.loghead pageDirectoryBase

set_option maxRecDepth 4096 in
/-- The complete translated internal wrapper with the three named operations supplied. -/
theorem dispatch_equation (member ctri : Binary) (walk : Walk) (args : Fin 10 → Object) :
    dispatch member ctri walk args = eval member ctri walk Source.dispatchFormals Source.dispatch
      (by rfl) args := rfl

end Silmaril.Logic.ACL2.X86Run.WithStep.NoTlbWalkBoundary
