module
public import Silmaril.Wasm.V1.SOS.Success.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Success.Proofs
open Silmaril.Wasm.Execution.Core
open Silmaril.Wasm.SingleThreaded.Det

 theorem allocation (H : Type) (n : Nat) : allocModule? ({} : Store H) (source n) [] [] [] [] =
    some ((entry H n).store, (entry H n).frame.module) := rfl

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
  have hi := (NopFamily.instantiated Silmaril.Wasm.Execution.Runtime.noHostCalls
    ({} : V1.Execution.Store H) n).toLime Transport.nohost_lime
  have bounds : Silmaril.Wasm.Lime1.Execution.InstantiationBounds
      ({} : Silmaril.Wasm.Lime1.Execution.Store H) (NopFamily.sourceModule n).toLime := by
    constructor <;> simp [Silmaril.Wasm.Lime1.Execution.StoreWF, NopFamily.sourceModule, Module.toLime]
  obtain ⟨c, d, hi, _⟩ := hi.toCore (Transport.nohost_core Reflection.targetHost) bounds
  exact instantiate_inv hi ▸ hi

 theorem start_step (H : Type) (n : Nat) :
    Step .spec Reflection.targetHost (entry H n) (mapped H n) :=
  .call (a := 0) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (NopFamily.instanceFor ({} : V1.Execution.Store H)) (NopFamily.function n).toLime)) rfl rfl

 theorem start_successor {H : Type} {n : Nat} {d : Config H}
    (h : Step .spec Reflection.targetHost (entry H n) d) : d = mapped H n := by
  obtain ⟨a, fi, hx, hf, hd⟩ := h.call_vals_inv (us := [])
  have ha : a = 0 := Option.some.inj hx.symm
  subst a
  have hfi : fi = Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (NopFamily.instanceFor ({} : V1.Execution.Store H)) (NopFamily.function n).toLime) :=
    Option.some.inj (hf.symm.trans (by rfl))
  subst fi
  exact hd

 theorem invoke_successor {H : Type} {n : Nat} {d : Config H}
    (h : Step .spec Reflection.targetHost (mapped H n) d) : d = config H n (.body n) := by
  let fi : FuncInst H := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (NopFamily.instanceFor ({} : V1.Execution.Store H)) (NopFamily.function n).toLime)
  have hf : (mapped H n).store.funcs[0]? = some fi := rfl
  have he := h.callRef_wasm_inv_exact (vs := []) (a := 0) (fi := fi)
    (code := (NopFamily.function n).toLime.toCore) (by trivial) hf rfl
    (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl
  have hb : (NopFamily.function n).toLime.toCore.body = List.replicate n Silmaril.Wasm.Instr.nop := by
    simp [V1.Func.toLime_toCore, NopFamily.function, V1.Func.toCore,
      V1.Expr.toCore_eq_map, V1.Instr.toCore]
  have hframe : Frame.forCall fi.module [] (NopFamily.function n).toLime.toCore.locals = (mapped H n).frame := rfl
  rw [hb, hframe] at he
  simpa [config, mapped, Silmaril.Wasm.Execution.Runtime.Config.toCore,
    expression, Validation.Ty.length] using he
end Silmaril.Wasm.V1.SOS.Success.Proofs
