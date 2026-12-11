module

public import Silmaril.Machine.Ghidra.Varint.Codec.Thms
public import Silmaril.Machine.Ghidra.Varint.Short.Defs

/-! A completed invocation keeps its outcome at every larger fuel.
This includes errors other than instruction exhaustion. -/

namespace Silmaril.Machine.Ghidra.Varint.Short.Proofs

open Codec

private theorem throw_eq {α : Type} (e : Fault) : (throw e : Except Fault α) = .error e := rfl

private theorem region_finite (l : Layout) (s : State) (k : Kind) (p n : Nat) :
    region l s k p n ≠ .error .exhausted := by
  simp only [region, bind, Except.bind, pure, Except.pure, throw_eq]
  grind only

private theorem store_finite (l : Layout) (s : State) (p n v : Nat) :
    store l s p n v ≠ .error .exhausted := by
  simp only [store, bind, Except.bind, pure, Except.pure, throw_eq]
  grind only [region_finite]

private theorem load_finite (l : Layout) (s : State) (p : Nat) :
    load l s p ≠ .error .exhausted := by
  simp only [load, bind, Except.bind, pure, Except.pure, throw_eq]
  grind only [region_finite]

public theorem putSpec_finite (x : UInt64) (s : State) (l : Layout) :
    putSpec x s l ≠ .error .exhausted := by
  simp only [putSpec, bind, Except.bind, pure, Except.pure, throw_eq]
  grind only [store_finite]

public theorem getSpec_finite (s : State) (l : Layout) :
    getSpec s l ≠ .error .exhausted := by
  simp only [getSpec, bind, Except.bind, pure, Except.pure, throw_eq]
  grind only [store_finite, load_finite]

private theorem execute_mono {p : List Instr} {l : Layout} {n m pc : Nat} {r : Regs} {s : State}
    (le : n ≤ m) (finite : execute p l n pc r s ≠ .error .exhausted) :
    execute p l m pc r s = execute p l n pc r s := by
  induction n generalizing m pc r s with
  | zero => exact (finite rfl).elim
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [execute] at finite ⊢
      cases hi : p.find? (·.pc == pc) with
      | none => rfl
      | some i =>
        simp only [hi] at finite ⊢
        cases hf : i.step l r s with
        | error _ => rfl
        | ok flow =>
          cases flow with
          | done => rfl
          | next pc' r' s' =>
            rw [hf] at finite
            exact ih (Nat.le_of_succ_le_succ le) finite

private theorem invoke_mono {e : Entry} {l : Layout} {x : UInt64} {s : State} {n m : Nat}
    (le : n ≤ m) (finite : invoke code e l x s n ≠ .error .exhausted) :
    invoke code e l x s m = invoke code e l x s n := by
  by_cases hv : l.valid
  · have hf : execute code l n e.pc (initial e l x) s ≠ .error .exhausted := by
      intro h
      apply finite
      simp [invoke, hv, h, bind, Except.bind]
    simp only [invoke, execute_mono le hf]
  · simp [invoke, hv, bind, Except.bind, throw_eq]

public theorem finite_iff {entry : Entry} {l : Layout} {x : UInt64} {s : State} {n : Nat}
    {expected : Except Fault (UInt64 × State)} (known : invoke code entry l x s n = expected)
    (finite : expected ≠ .error .exhausted) (y : Except Fault (UInt64 × State)) :
    (∃ fuel, invokeChecked code entry l x s fuel = y ∧ y ≠ .error .exhausted) ↔ y = expected := by
  simp only [invokeChecked_code]
  constructor
  · rintro ⟨m, hm, hy⟩
    rcases Nat.le_total m n with h | h
    · rw [← hm, ← invoke_mono h (hm ▸ hy), known]
    · rw [← hm, invoke_mono h (known ▸ finite), known]
  · rintro rfl
    exact ⟨n, known, finite⟩

end Silmaril.Machine.Ghidra.Varint.Short.Proofs
