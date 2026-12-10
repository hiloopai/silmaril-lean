module

public import Silmaril.X86.ABI.Contract.Defs
public import Silmaril.X86.ABI.Linux.Contract
public import Silmaril.X86.ABI.SysV.Contract.Defs
public import Silmaril.X86.ABI.Bridge.Linux.Defs
public import Silmaril.X86.ABI.Bridge.SysV.Defs

/-!
# Executable x86 ABI descriptions

Both clients expose their native data and an adapter to the shared contract.
Import `Contract.Defs` for the shared vocabulary alone or
`SysV.Layout.Defs` for the independent LP64 type language.
-/
