module

public import Silmaril.Wasm.V1.SOS.Reflection.Defs

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Reflection.Proofs
open Silmaril.Wasm.Execution.Core
open Silmaril.Wasm.Cfg.ProfileFree
open Silmaril.Wasm.SingleThreaded (profile)

 theorem free (H : Type) (n : Nat) : ConfigFree (entry H n) := by
  constructor
  · intro a ha
    change a ∈ [.ref (.func 0), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact .ref _
    · exact .callRefType _
  · intro fi hfi code hc i hi
    change fi ∈ [Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.wasm ⟨[], []⟩ (TrapStart.instanceFor ({} : V1.Execution.Store H)) (TrapStart.function n).toLime)] at hfi
    simp only [List.mem_singleton] at hfi
    subst fi
    cases hc
    have hb : (TrapStart.function n).toLime.toCore.body =
        List.replicate n Silmaril.Wasm.Instr.nop ++ [.unreachable] := by
      simp [V1.Func.toLime_toCore, TrapStart.function, V1.Func.toCore,
        V1.Expr.toCore_eq_map, V1.Instr.toCore]
    rw [hb] at hi
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hi
    rcases hi with ⟨_, rfl⟩ | rfl <;> exact .atom (by simp [Cfg.DanglingTyped.Structured]) (by simp [PSens])

 theorem trap_run (H : Type) (n : Nat) :
    ∃ d, Entry.Finishes .spec targetHost (entry H n) d .trap := by
  obtain ⟨d, hd, _, ho⟩ := Transport.core_trace Transport.nohost_lime (Transport.nohost_core targetHost) (H := H) n
  exact ⟨d, hd, ho⟩

 theorem finishes_unique {H : Type} {n : Nat} {a b : Config H} {r q : Result}
    (ha : Entry.Finishes .spec targetHost (entry H n) a r)
    (hb : Entry.Finishes .spec targetHost (entry H n) b q) : a = b ∧ r = q := by
  have fa := Entry.profileFree_steps (Q := profile (fun _ _ _ _ => false)) (free H n) ha.1
  have fb := Entry.profileFree_steps (Q := profile (fun _ _ _ _ => false)) (free H n) hb.1
  exact Entry.finishes_unique ⟨fa, ha.2⟩ ⟨fb, hb.2⟩

 theorem result_iff (H : Type) (n : Nat) (r : Result) :
    (∃ d, Entry.Finishes .spec targetHost (entry H n) d r) ↔ r = .trap := by
  obtain ⟨t, ht⟩ := trap_run H n
  constructor
  · rintro ⟨d, hd⟩
    exact (finishes_unique hd ht).2
  · rintro rfl
    exact ⟨t, ht⟩

 theorem finite_observation_iff (H : Type) (n : Nat) (b : Behaviour Val) :
    (∃ d r, Entry.Finishes .spec targetHost (entry H n) d r ∧ b = r.toBehaviour) ↔ b = .traps := by
  constructor
  · rintro ⟨d, r, hr, rfl⟩
    have he := (result_iff H n r).mp ⟨d, hr⟩
    subst r; rfl
  · rintro rfl
    obtain ⟨d, hr⟩ := trap_run H n
    exact ⟨d, .trap, hr, rfl⟩

 theorem behaviour_iff (H : Type) (n : Nat) (b : Behaviour Val) (hb : b ≠ .diverges) :
    b ∈ behavioursOf .spec targetHost (entry H n) ↔ b = .traps := by
  constructor
  · intro h
    rcases h with ⟨d, r, hr, hc, he⟩ | ⟨he, _⟩
    · exact (finite_observation_iff H n b).mp ⟨d, r, ⟨hr, hc⟩, he⟩
    · exact (hb he).elim
  · intro he
    obtain ⟨d, r, hr, ho⟩ := (finite_observation_iff H n b).mpr he
    exact .inl ⟨d, r, hr.1, hr.2, ho⟩

 theorem behaviour_cases (H : Type) (n : Nat) {b : Behaviour Val}
    (hb : b ∈ behavioursOf .spec targetHost (entry H n)) : b = .traps ∨ b = .diverges := by
  by_cases hd : b = .diverges
  · exact .inr hd
  · exact .inl ((behaviour_iff H n b hd).mp hb)

 theorem native_result_iff (H : Type) (n : Nat) (r : Silmaril.Wasm.Execution.Runtime.Result) :
    (∃ d, Entry.Finishes .spec targetHost (entry H n) d r.toCore) ↔
      V1.Execution.Instantiation Silmaril.Wasm.Execution.Runtime.noHostCalls ({} : V1.Execution.Store H)
        (TrapStart.sourceModule n) [] (TrapStart.prepared ({} : V1.Execution.Store H) n).store
        (TrapStart.prepared ({} : V1.Execution.Store H) n).module r := by
  rw [result_iff, TrapStart.instantiation_iff]
  cases r <;> simp [Silmaril.Wasm.Execution.Runtime.Result.toCore]
end Silmaril.Wasm.V1.SOS.Reflection.Proofs
