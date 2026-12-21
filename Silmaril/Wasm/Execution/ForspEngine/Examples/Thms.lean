module

public import Silmaril.Wasm.Execution.ForspEngine.Examples.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Device.Instance.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Providers.Thms
import Silmaril.Proofs.Wasm.Execution.ForspEngine.Examples.Link

/-! # Linking the Forsp example dictionary -/

public section
namespace Silmaril.Wasm.Execution.ForspEngine.Examples

open ForthEngine

theorem table_ok : Words.check table = .ok () := Proofs.table_ok

variable {H : Type} {s : Core.Store H} {sx : Signedness} {a d m n : Nat} {dict : Words.Dictionary}

/-- The two providers may be placed at different bases in a larger store. -/
theorem resolve_table (ha : Providers.Installed sx s a) (hd : Device.Installed n s d m)
    (arithmetic : dict "dict" = some (Providers.modInst a))
    (device : dict "device" = some (Device.modInst d m)) :
    Words.resolveAll? s dict table = some (Providers.addresses a ++ Device.addresses d) :=
  Proofs.resolve_table ha hd arithmetic device

/-- Install the arithmetic provider first and the independent memory provider next. -/
theorem resolve_appended (sx : Signedness) (n : Nat) (s : Core.Store H)
    (arithmetic : dict "dict" = some (Providers.modInst s.funcs.length))
    (device : dict "device" = some (Device.modInst (Providers.store sx s).funcs.length s.mems.length)) :
    Words.resolveAll? (Device.initStore n (Providers.store sx s)) dict table =
      some (Providers.addresses s.funcs.length ++ Device.addresses (Providers.store sx s).funcs.length) :=
  resolve_table (Providers.installed_of_prefix (Providers.installed sx s) (List.prefix_append _ _))
    (Device.installed n (Providers.store sx s)) arithmetic device

end Silmaril.Wasm.Execution.ForspEngine.Examples
