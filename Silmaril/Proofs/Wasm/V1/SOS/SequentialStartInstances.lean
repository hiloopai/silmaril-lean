module
public import Silmaril.Wasm.V1.SOS.SequentialStart.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.SequentialStart.Proofs
open Silmaril.Wasm.Execution.Core

 theorem adequate (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) :
    Adequate (coreHost A B E q D₀ D₁) (firstSuccess A E) (firstTrap A E) (secondReply B q) D₀ (fun _ => D₁) := by
  constructor
  · intro t r
    change (([] : List Val) = [] ∧ t = changed ∧ r = (if E then .trap else .values []) ∧ A) ↔ _
    cases E <;> simp [firstSuccess, firstTrap, and_comm, and_left_comm, and_assoc]
  · change (([] : List Val) = [] ∧ D₀) ↔ D₀
    simp
  · rintro s ⟨hA, hE, rfl⟩ t r
    change (([] : List Val) = [] ∧ t = changed ∧ r = q.toCore ∧ B) ↔ _
    simp [secondReply, and_comm, and_left_comm, and_assoc]
  · rintro s ⟨hA, hE, rfl⟩
    change (([] : List Val) = [] ∧ D₁) ↔ D₁
    simp
  · rintro s ⟨hA, hE, rfl⟩
    rfl

 theorem reply_sound (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) :
    ReplySound (runtimeHost A B E q D₀ D₁) (firstSuccess A E) (firstTrap A E) (secondReply B q) D₀ (fun _ => D₁) := by
  constructor
  · rintro t ⟨hA, hE, rfl⟩
    refine ⟨nativeChanged, ?_, rfl⟩
    change ([] : List Silmaril.Wasm.Execution.Runtime.Value) = [] ∧ nativeChanged = HostMutation.change prepared.store ∧
      (.trap : NativeResult) = (if E then .trap else .values []) ∧ A
    rw [hE]
    exact ⟨rfl, rfl, rfl, hA⟩
  · rintro s ⟨hA, hE, rfl⟩
    refine ⟨nativeChanged, ?_, rfl, rfl⟩
    change ([] : List Silmaril.Wasm.Execution.Runtime.Value) = [] ∧ nativeChanged = HostMutation.change prepared.store ∧
      (.values [] : NativeResult) = (if E then .trap else .values []) ∧ A
    rw [hE]
    exact ⟨rfl, rfl, rfl, hA⟩
  · rintro s t r ⟨hA, hE, rfl⟩ ⟨hB, rfl, rfl⟩
    refine ⟨nativeChanged, nativeChanged, ?_, rfl, ?_, rfl, rfl⟩
    · change ([] : List Silmaril.Wasm.Execution.Runtime.Value) = [] ∧ nativeChanged = HostMutation.change prepared.store ∧
        (.values [] : NativeResult) = (if E then .trap else .values []) ∧ A
      rw [hE]
      exact ⟨rfl, rfl, rfl, hA⟩
    · exact ⟨rfl, rfl, rfl, hB⟩
  · intro hd; exact ⟨rfl, hd⟩
  · rintro s ⟨hA, hE, rfl⟩ hd
    refine ⟨nativeChanged, ?_, rfl, ⟨rfl, hd⟩, rfl⟩
    change ([] : List Silmaril.Wasm.Execution.Runtime.Value) = [] ∧ nativeChanged = HostMutation.change prepared.store ∧
      (.values [] : NativeResult) = (if E then .trap else .values []) ∧ A
    rw [hE]
    exact ⟨rfl, rfl, rfl, hA⟩

 theorem lime_compatible (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) :
    Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime
      (runtimeHost A B E q D₀ D₁) (runtimeHost A B E q D₀ D₁) := by
  intro h s args out ho
  cases out with
  | returned t r =>
    cases he : s.globals.isEmpty <;>
      simp only [runtimeHost, Silmaril.Wasm.Execution.Runtime.Store.mapCode, he, Bool.false_eq_true, ite_false, ite_true] at ho ⊢
    all_goals rcases ho with ⟨ha, rfl, hr, hA⟩; exact ⟨ha, rfl, hr, hA⟩
  | diverged => exact ho

 theorem core_compatible (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost A B E q D₀ D₁) (coreHost A B E q D₀ D₁) := by
  constructor
  · intro h s args t r ho hwf
    cases he : s.globals.isEmpty <;> simp only [runtimeHost, he, Bool.false_eq_true, ite_false, ite_true] at ho
    · rcases ho with ⟨_, rfl, _, _⟩; exact ⟨hwf, Silmaril.ListExt.refl _ _⟩
    · rcases ho with ⟨_, rfl, _, _⟩; exact ⟨HostMutation.wf s hwf, HostMutation.frontier s⟩
  · intro h s args out sc ho hs
    have hb := congrArg (fun t : Store Unit => t.globals.isEmpty) hs
    simp only [Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase,
      Silmaril.Wasm.Execution.Runtime.Store.toCore, List.isEmpty_map] at hb
    cases out with
    | returned t r =>
      cases he : s.globals.isEmpty <;> simp only [runtimeHost, he, Bool.false_eq_true, ite_false, ite_true] at ho
      · rcases ho with ⟨ha, rfl, rfl, hB⟩
        subst args
        refine ⟨.returned sc r.toCore, ?_, hs, rfl⟩
        simp [coreHost, hb, he, hB]
      · rcases ho with ⟨ha, rfl, rfl, hA⟩
        subst args
        refine ⟨.returned (HostMutation.coreChange sc) (if E then Result.trap else .values []), ?_, ?_, ?_⟩
        · simp [coreHost, hb, he, hA]
        · change Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase (HostMutation.coreChange sc) = (HostMutation.change s).toCore
          rw [HostMutation.erase_change, hs, HostMutation.change_square]
        · cases E <;> rfl
    | diverged =>
      refine ⟨.diverged, ?_, trivial⟩
      simpa [runtimeHost, coreHost, hb] using ho
end Silmaril.Wasm.V1.SOS.SequentialStart.Proofs
