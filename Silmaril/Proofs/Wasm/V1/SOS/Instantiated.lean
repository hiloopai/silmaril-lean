module
public import Silmaril.Wasm.V1.SOS.Instantiated.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Instantiated.Proofs
open Silmaril.Wasm.Execution.Core

 theorem allocation (H : Type) (n : Nat) :
    allocModule? ({} : Store H) (source n) [] [] [] [] =
      some ((entry H n).store, (entry H n).frame.module) := by
  rfl

 theorem instantiate_inv {H : Type} {n : Nat} {c : Config H}
    (h : Instantiate .spec Reflection.targetHost {} (source n) [] c) : c = entry H n := by
  obtain ⟨s₁, s₂, s₃, s₄, f₁, f₂, f₃, valsG, refsT, refsE, mi, hg, ht, he, ha, hc⟩ := h.run
  change EvalGlobals _ _ _ _ [] [] _ _ _ at hg
  cases hg
  change EvalExprs _ _ _ _ [] _ _ _ at ht
  cases ht
  change EvalExprss _ _ _ _ [] _ _ _ at he
  cases he
  rw [allocation H n] at ha
  cases ha
  exact hc

 theorem exists_entry (H : Type) (n : Nat) :
    Instantiate .spec Reflection.targetHost {} (source n) [] (entry H n) := by
  obtain ⟨c, d, hi, _⟩ := Transport.core_instantiation Transport.nohost_lime
    (Transport.nohost_core Reflection.targetHost) (H := H) n
  exact instantiate_inv hi ▸ hi

 theorem instantiate_iff (H : Type) (n : Nat) (c : Config H) :
    Instantiate .spec Reflection.targetHost {} (source n) [] c ↔ c = entry H n := by
  constructor
  · exact instantiate_inv
  · rintro rfl
    exact exists_entry H n

 theorem entry_step (H : Type) (n : Nat) :
    Step .spec Reflection.targetHost (entry H n) (Reflection.entry H n) := by
  exact .call (a := 0) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (TrapStart.instanceFor ({} : V1.Execution.Store H)) (TrapStart.function n).toLime)) rfl rfl

 theorem successor {H : Type} {n : Nat} {d : Config H}
    (h : Step .spec Reflection.targetHost (entry H n) d) : d = Reflection.entry H n := by
  obtain ⟨a, fi, hx, hf, hd⟩ := h.call_vals_inv (us := [])
  have ha : a = 0 := Option.some.inj hx.symm
  subst a
  have hfi : fi = Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (TrapStart.instanceFor ({} : V1.Execution.Store H)) (TrapStart.function n).toLime) := by
    exact Option.some.inj (hf.symm.trans (by rfl))
  subst fi
  exact hd
end Silmaril.Wasm.V1.SOS.Instantiated.Proofs
