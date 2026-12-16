module

public import Silmaril.Wasm.Execution.ForspEngine.Examples.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Device.Instance.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Providers.Thms
import Silmaril.Wasm.Execution.ForthEngine.Words.Thms

/-! # Resolving arithmetic and device exports in a shared store -/

public section
namespace Silmaril.Wasm.Execution.ForspEngine.Examples.Proofs

open ForthEngine

theorem table_ok : Words.check table = .ok () := by
  simp only [table, Providers.table, Device.table, Providers.words, Device.words, Words.check,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, Words.Descriptor.key,
    String.toLower, String.map_eq_internal]
  rfl

variable {H : Type} {s : Core.Store H} {sx : Signedness} {a d m n : Nat} {dict : Words.Dictionary}

theorem resolve_table (ha : Providers.Installed sx s a) (hd : Device.Installed n s d m)
    (arithmetic : dict "dict" = some (Providers.modInst a))
    (device : dict "device" = some (Device.modInst d m)) :
    Words.resolveAll? s dict table = some (Providers.addresses a ++ Device.addresses d) := by
  have word (w : Providers.Word) : Words.Resolves s dict w.descriptor (a + w.index) :=
    ⟨_, by cases w <;> exact arithmetic, Providers.export_eq a w, _, _, ha w⟩
  have tail := Words.resolveAll?_iff.mp (Device.resolveAll_of_lookup hd device)
  exact Words.resolveAll?_iff.mpr
    (.cons (word .limit) (.cons (word .assert) (.cons (word .divmod) (.cons (word .quot) tail))))

end Silmaril.Wasm.Execution.ForspEngine.Examples.Proofs
