module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Model
import Silmaril.Wasm.Execution.ForthEngine.Device.Memory.Thms

/-! # State, arity and separation laws for the word ABI -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device.Proofs

open Core

variable {H : Type} {s : Store H} {d : State} {n base addr : Nat}

theorem accepts (w : Word) (xs : List Cell) :
    (∃ q : Call, q.word = w ∧ q.args = xs) ↔ xs.length = w.signature.inputs := by
  constructor
  · rintro ⟨q, rfl, rfl⟩
    cases q <;> rfl
  · intro h
    cases w <;> rcases xs with _ | ⟨i, _ | ⟨j, _ | ⟨k, ks⟩⟩⟩ <;>
      simp [Word.signature, Word.descriptor] at h
    · exact ⟨.fetch i, rfl, rfl⟩
    · exact ⟨.store i j, rfl, rfl⟩

theorem output_arity (q : Call) {xs : List Cell} (h : (step n d q).2 = some xs) :
    xs.length = q.word.signature.outputs := by
  cases q <;> simp only [step] at h <;> split at h
  all_goals cases h
  all_goals rfl

theorem trap_unchanged {q : Call} (h : (step n d q).2 = none) :
    (step n d q).1 = d ∧ post n addr s q = s := by
  cases q <;> simp only [step] at h <;> split at h
  all_goals first | contradiction | simp [step, post, *]

theorem post_local (q : Call) :
    post n addr s q = s ∨ ∃ mi, post n addr s q = s.setMem addr mi := by
  cases q with
  | fetch i => exact .inl rfl
  | store v i =>
    simp only [post]
    split
    · split
      · exact .inl rfl
      · split
        · exact .inl rfl
        · exact .inr ⟨_, rfl⟩
    · exact .inl rfl

theorem post_live (live : Live n base addr s d) (q : Call) :
    Live n base addr (post n addr s q) (step n d q).1 := by
  cases q with
  | fetch i =>
    simp only [post, step]
    split <;> exact live
  | store v i =>
    by_cases hi : i.toNat < n
    · obtain ⟨mi, hm, hr⟩ := live.memory
      obtain ⟨bs, hw, rep⟩ := hr.store hi v
      simp only [post, step, ite_eq_left hi, hm, hw]
      refine ⟨live.installed, _, ?_, rep⟩
      exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hm).1
    · simpa only [post, step, ite_eq_right hi] using live

end Silmaril.Wasm.Execution.ForthEngine.Device.Proofs
