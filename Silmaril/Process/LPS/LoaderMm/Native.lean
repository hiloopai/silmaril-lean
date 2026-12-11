module

public import Silmaril.Process.LPS.LoaderMm.Thms
public import Silmaril.Process.LPS.NativeX86All

/-! Native x86-64 syscall table with the loader-only arms installed. -/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Process.LPS.NativeX86

def loaderArms : List SpecArm :=
  [arm 9 "mmap" (fun i => mmapLoaderSpec (i.arg 0) (i.arg 1) (i.arg 2) (i.arg 3) (i.arg 4) (i.arg 5)),
   arm 10 "mprotect" (fun i => mprotectLoaderSpec (i.arg 0) (i.arg 1) (i.arg 2)),
   arm 257 "openat" (fun i => openatStoreSpec (i.arg 0) (i.arg 1) (i.arg 2))]

def loaderOverrides : List SpecArm :=
  loaderArms ++ All.familyReferenceArms.filter (fun a => (lookupArm loaderArms a.no).isNone)

def loaderTable : List SpecArm :=
  All.extensionArms ++ tableWithFamilies specTable loaderOverrides

def loaderSyscallSpec : Sys SyscallEffect := dispatch loaderTable

theorem loaderOverrides_wf : FamiliesWfFor specTable loaderOverrides := by decide +kernel

theorem loaderTable_nodup : (armNumbers loaderTable).Nodup := by decide +kernel

end Silmaril.Process.LPS.NativeX86
