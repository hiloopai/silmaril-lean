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

 theorem not_result (H : Type) (n : Nat) (r : Result) : (entry H n).code ≠ r.toAdmin := by
  cases r with
  | values vs =>
    intro h
    change [Admin.plain (.call ⟨0⟩)] = vals vs at h
    have hm : Admin.plain (.call ⟨0⟩) ∈ vals vs := by rw [← h]; exact List.mem_cons_self
    exact Silmaril.Wasm.SingleThreaded.Det.mem_vals hm rfl
  | trap => simp [entry, Result.toAdmin]
  | throw a => simp [entry, Result.toAdmin]

 theorem finishes_iff (H : Type) (n : Nat) (d : Config H) (r : Result) :
    Entry.Finishes .spec Reflection.targetHost (entry H n) d r ↔
      Entry.Finishes .spec Reflection.targetHost (Reflection.entry H n) d r := by
  constructor
  · rintro ⟨hs, hc⟩
    rcases hs.cases_head with rfl | ⟨e, he, hd⟩
    · exact False.elim (not_result H n r hc)
    · rw [successor he] at hd
      exact ⟨hd, hc⟩
  · rintro ⟨hs, hc⟩
    exact ⟨(Relation.ReflTransGen.single (entry_step H n)).trans hs, hc⟩

 theorem no_divergence (H : Type) (n : Nat) :
    ¬ Diverges .spec Reflection.targetHost (entry H n) := by
  intro h
  obtain ⟨d, hs, hd⟩ := h.unfold
  rw [successor hs] at hd
  exact Termination.entry_no_divergence H n hd

 theorem behaviour_iff (H : Type) (n : Nat) (b : Behaviour Val) :
    b ∈ behavioursOf .spec Reflection.targetHost (entry H n) ↔ b = .traps := by
  constructor
  · rintro (⟨d, r, hs, hc, hb⟩ | ⟨_, hd⟩)
    · exact (Reflection.finite_observation_iff H n b).mp
        ⟨d, r, (finishes_iff H n d r).mp ⟨hs, hc⟩, hb⟩
    · exact False.elim (no_divergence H n hd)
  · intro hb
    obtain ⟨d, r, hf, he⟩ := (Reflection.finite_observation_iff H n b).mpr hb
    have hf' := (finishes_iff H n d r).mpr hf
    exact .inl ⟨d, r, hf'.1, hf'.2, he⟩

 theorem behaviours_eq (H : Type) (n : Nat) :
    behavioursOf .spec Reflection.targetHost (entry H n) = {Behaviour.traps} := by
  ext b
  exact behaviour_iff H n b

 theorem instantiated_behaviours {H : Type} {n : Nat} {c : Config H}
    (h : Instantiate .spec Reflection.targetHost {} (source n) [] c) :
    behavioursOf .spec Reflection.targetHost c = {Behaviour.traps} := by
  rw [instantiate_inv h]
  exact behaviours_eq H n

 theorem instantiated_no_divergence {H : Type} {n : Nat} {c : Config H}
    (h : Instantiate .spec Reflection.targetHost {} (source n) [] c) :
    ¬ Diverges .spec Reflection.targetHost c := by
  rw [instantiate_inv h]
  exact no_divergence H n
end Silmaril.Wasm.V1.SOS.Instantiated.Proofs
