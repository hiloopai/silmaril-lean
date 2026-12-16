module

public import Silmaril.X86.ABI.SQLite.CallsABI.Thms
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Views.Thms

/-! The two nominal views give identical x86 observations. These
equalities concern packets at the boundary. They cannot reconstruct a
pointer from bits, or validate a change of address space. -/

public section
namespace Silmaril.SSA.SQLite.CallsABI.X64

open Silmaril.Machine.SystemV.Abi
open Silmaril.X86 (State)

private theorem void_obs {b : Nominal.Body} (s : Nominal.Site b)
    (obs : (z : Sigma Site) → Option (z.2.decl.sig.Args × z.2.decl.sig.Ret)) :
    HEq (obs ⟨_, s.voidPtr.erase⟩) (obs ⟨_, s.erase⟩) := by
  rw [Nominal.void_site]

/-- Both decoding success with all bits and rejection are preserved. -/
theorem sysv_views {b : Nominal.Body} (site : Nominal.Site b) (links : Bindings)
    (call : Ffi.Call) (final : Ffi.State) :
    HEq (observeSysV? site.voidPtr.erase links call final)
      (observeSysV? site.erase links call final) :=
  void_obs site fun z => observeSysV? z.2 links call final

theorem linux_views {b : Nominal.Body} (site : Nominal.Site b) (before after : State) :
    HEq (observeLinux? site.voidPtr.erase before after) (observeLinux? site.erase before after) :=
  void_obs site fun z => observeLinux? z.2 before after

end Silmaril.SSA.SQLite.CallsABI.X64
