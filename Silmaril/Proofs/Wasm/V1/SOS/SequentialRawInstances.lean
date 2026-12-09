module
public import Silmaril.Wasm.V1.SOS.SequentialRaw.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.SequentialRaw.Proofs
open Silmaril.Wasm.Execution.Core

 theorem adequate (p : Values) (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) :
    Adequate (coreHost p A B E q D₀ D₁) (firstSuccess p A E) (firstTrap A E) (secondReply B q) D₀ (fun _ => D₁) := by
  constructor
  · intro t r
    change (([] : List Val) = [] ∧ t = changed ∧ r = (if E then .trap else .values (coreValues p)) ∧ A) ↔ _
    cases E <;> simp [firstSuccess, firstTrap, SequentialStart.firstTrap, Silmaril.Wasm.Execution.Runtime.Result.toCore, coreValues, and_comm, and_left_comm, and_assoc]
  · change (([] : List Val) = [] ∧ D₀) ↔ D₀
    simp
  · rintro v s ⟨hA, hE, rfl, rfl⟩ t r
    change (([] : List Val) = [] ∧ t = changed ∧ r = q.toCore ∧ B) ↔ _
    simp [secondReply, SequentialStart.secondReply, and_comm, and_left_comm, and_assoc]
  · rintro v s ⟨hA, hE, rfl, rfl⟩
    change (([] : List Val) = [] ∧ D₁) ↔ D₁
    simp
  · rintro v s ⟨hA, hE, rfl, rfl⟩
    rfl

 theorem reply_sound (p : Values) (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) :
    ReplySound (runtimeHost p A B E q D₀ D₁) (firstSuccess p A E) (firstTrap A E) (secondReply B q) D₀ (fun _ => D₁) := by
  constructor
  · rintro t ⟨hA, hE, rfl⟩
    refine ⟨nativeChanged, ?_, rfl⟩
    change ([] : List Silmaril.Wasm.Execution.Runtime.Value) = [] ∧ nativeChanged = HostMutation.change prepared.store ∧
      (.trap : NativeResult) = (if E then .trap else .values p) ∧ A
    rw [hE]
    exact ⟨rfl, rfl, rfl, hA⟩
  · rintro v s ⟨hA, hE, rfl, rfl⟩
    refine ⟨nativeChanged, ?_, rfl, rfl⟩
    change ([] : List Silmaril.Wasm.Execution.Runtime.Value) = [] ∧ nativeChanged = HostMutation.change prepared.store ∧
      (.values v : NativeResult) = (if E then .trap else .values v) ∧ A
    rw [hE]
    exact ⟨rfl, rfl, rfl, hA⟩
  · rintro v s t r ⟨hA, hE, rfl, rfl⟩ ⟨hB, rfl, rfl⟩
    refine ⟨nativeChanged, nativeChanged, ?_, rfl, ?_, rfl, rfl⟩
    · change ([] : List Silmaril.Wasm.Execution.Runtime.Value) = [] ∧ nativeChanged = HostMutation.change prepared.store ∧
        (.values v : NativeResult) = (if E then .trap else .values v) ∧ A
      rw [hE]
      exact ⟨rfl, rfl, rfl, hA⟩
    · exact ⟨rfl, rfl, rfl, hB⟩
  · intro hd; exact ⟨rfl, hd⟩
  · rintro v s ⟨hA, hE, rfl, rfl⟩ hd
    refine ⟨nativeChanged, ?_, rfl, ⟨rfl, hd⟩, rfl⟩
    change ([] : List Silmaril.Wasm.Execution.Runtime.Value) = [] ∧ nativeChanged = HostMutation.change prepared.store ∧
      (.values v : NativeResult) = (if E then .trap else .values v) ∧ A
    rw [hE]
    exact ⟨rfl, rfl, rfl, hA⟩

 theorem lime_compatible (p : Values) (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) :
    Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime
      (runtimeHost p A B E q D₀ D₁) (runtimeHost p A B E q D₀ D₁) := by
  intro h s args out ho
  cases out with
  | returned t r =>
    cases he : s.globals.isEmpty <;>
      simp only [runtimeHost, Silmaril.Wasm.Execution.Runtime.Store.mapCode, he, Bool.false_eq_true, ite_false, ite_true] at ho ⊢
    all_goals rcases ho with ⟨ha, rfl, hr, hA⟩; exact ⟨ha, rfl, hr, hA⟩
  | diverged => exact ho

 theorem core_compatible (p : Values) (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost p A B E q D₀ D₁) (coreHost p A B E q D₀ D₁) := by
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
        refine ⟨.returned (HostMutation.coreChange sc) (if E then Result.trap else .values (coreValues p)), ?_, ?_, ?_⟩
        · simp [coreHost, hb, he, hA]
        · change Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase (HostMutation.coreChange sc) = (HostMutation.change s).toCore
          rw [HostMutation.erase_change, hs, HostMutation.change_square]
        · cases E <;> rfl
    | diverged =>
      refine ⟨.diverged, ?_, trivial⟩
      simpa [runtimeHost, coreHost, hb] using ho
end Silmaril.Wasm.V1.SOS.SequentialRaw.Proofs
