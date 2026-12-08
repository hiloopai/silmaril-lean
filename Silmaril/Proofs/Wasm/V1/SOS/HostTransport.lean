module
public import Silmaril.Wasm.V1.SOS.HostTransport.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.HostTransport.Proofs
open Silmaril.Wasm.Execution.Core

 theorem lime_compatible (R : NativeResult → Prop) (D : Prop) :
    Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime
      (runtimeHost R D) (runtimeHost R D) := by
  intro h s args out ho
  cases out with
  | returned after r => rcases ho with ⟨ha, rfl, hr⟩; exact ⟨ha, rfl, hr⟩
  | diverged => exact ho

 theorem core_compatible (R : NativeResult → Prop) (D : Prop) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost R D) (coreHost R D) := by
  constructor
  · intro h s args after r ho hwf
    rcases ho with ⟨_, rfl, _⟩
    exact ⟨hwf, Silmaril.ListExt.refl _ _⟩
  · intro h s args out sc ho hs
    cases out with
    | returned after r =>
      rcases ho with ⟨ha, rfl, hr⟩
      subst args
      exact ⟨.returned sc r.toCore, ⟨rfl, rfl, r, hr, rfl⟩, hs, rfl⟩
    | diverged =>
      rcases ho with ⟨ha, hd⟩
      subst args
      exact ⟨.diverged, ⟨rfl, hd⟩, trivial⟩

 theorem bounds : Silmaril.Wasm.Lime1.Execution.InstantiationBounds limeStore HostStart.sourceModule.toLime := by
  have hwf : Silmaril.Wasm.Lime1.Execution.StoreWF limeStore := by
    constructor
    · intro i t m c h
      cases i <;> simp [limeStore, nativeStore, Silmaril.Wasm.Execution.Runtime.Store.mapCode,
        Silmaril.Wasm.Execution.Runtime.FuncInst.mapCode] at h
    · simp [limeStore, nativeStore, Silmaril.Wasm.Execution.Runtime.Store.mapCode]
  constructor
  · exact hwf
  all_goals simp [limeStore, nativeStore, Silmaril.Wasm.Execution.Runtime.Store.mapCode,
    HostStart.sourceModule, V1.Module.toLime]

 theorem allocation : allocModule? coreStore source [.func 0] [] [] [] = some (coreStore, frame.module) := rfl

 theorem instantiate_inv {host : HostSemantics Unit} {c : Config Unit}
    (h : Instantiate .spec host coreStore source [.func 0] c) : c = entry := by
  obtain ⟨s₁, s₂, s₃, s₄, f₁, f₂, f₃, valsG, refsT, refsE, mi, hg, ht, he, ha, hc⟩ := h.run
  change EvalGlobals _ _ _ _ [] [] _ _ _ at hg
  cases hg
  change EvalExprs _ _ _ _ [] _ _ _ at ht
  cases ht
  change EvalExprss _ _ _ _ [] _ _ _ at he
  cases he
  rw [allocation] at ha
  cases ha
  exact hc

 theorem exists_entry (host : HostSemantics Unit) : Instantiate .spec host coreStore source [.func 0] entry := by
  have hi := (HostStart.imports_iff nativeStore ⟨0⟩).mpr ⟨.host ⟨[], []⟩ (), rfl, rfl⟩
  have hp := V1.Execution.prepare?_toLime nativeStore HostStart.sourceModule [.func ⟨0⟩]
    (HostStart.prepare_exact nativeStore ⟨0⟩)
  obtain ⟨c, s, hc, _⟩ := Silmaril.Wasm.Lime1.Execution.prepare_core
    (tgt := host) bounds HostStart.valid.toLime hi.toLime hp
  exact instantiate_inv hc ▸ hc

 theorem start_step (host : HostSemantics Unit) : Step .spec host entry parked :=
  .call (a := 0) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.host ⟨[], []⟩ () : Silmaril.Wasm.Execution.Runtime.FuncInst Silmaril.Wasm.Lime1.Func Unit)) rfl rfl

 theorem start_successor {host : HostSemantics Unit} {d : Config Unit}
    (h : Step .spec host entry d) : d = parked :=
  h.call_inv_of (a := 0) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.host ⟨[], []⟩ () : Silmaril.Wasm.Execution.Runtime.FuncInst Silmaril.Wasm.Lime1.Func Unit)) rfl rfl

 theorem parked_step_iff (R : NativeResult → Prop) (D : Prop) (d : Config Unit) :
    Step .spec (coreHost R D) parked d ↔
      (∃ r, R r ∧ d = finished r.toCore) ∨ (D ∧ d = parked) := by
  constructor
  · intro h
    obtain ⟨vs₁, vs₂, ps, rs, hv, _, _, ho⟩ := h.callRef_host_inv (vs := [])
      (a := 0) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
        (.host ⟨[], []⟩ () : Silmaril.Wasm.Execution.Runtime.FuncInst Silmaril.Wasm.Lime1.Func Unit)) (hh := ())
      (by trivial) rfl rfl
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hv.symm
    rcases ho with ⟨s, res, ⟨_, hstore, r, hr, he⟩, hd⟩ | ⟨⟨_, hd⟩, he⟩
    · subst s res
      exact .inl ⟨r, hr, hd⟩
    · exact .inr ⟨hd, he⟩
  · rintro (⟨r, hr, rfl⟩ | ⟨hd, rfl⟩)
    · exact .callRefHost (vs := []) (ps := .nil) (rs := .nil) (by trivial) rfl
        (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl ⟨rfl, rfl, r, hr, rfl⟩
    · exact .callRefHostDiv (vs := []) (ps := .nil) (rs := .nil) (by trivial) rfl
        (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl ⟨rfl, hd⟩
end Silmaril.Wasm.V1.SOS.HostTransport.Proofs
