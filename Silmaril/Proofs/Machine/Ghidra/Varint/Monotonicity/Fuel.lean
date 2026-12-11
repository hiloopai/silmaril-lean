module

public import Silmaril.Machine.Ghidra.Varint.Monotonicity.Fuel
import Silmaril.Machine.Ghidra.Varint.Codec.Thms

namespace Silmaril.Machine.Ghidra.Varint.Monotonicity.Proofs

variable {S R : Type} (step : S → Tick S R) {n m : Nat}

public theorem scan_prefix (s : S) (le : n ≤ m) :
    (scan step n s).1 <+: (scan step m s).1 := by
  induction n generalizing s m with
  | zero => exact ⟨_, rfl⟩
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [scan]
      cases step s with
      | inr _ => exact List.prefix_rfl
      | inl t =>
        obtain ⟨xs, h⟩ := ih t (Nat.le_of_succ_le_succ le)
        exact ⟨xs, congrArg (List.cons (s, Sum.inl t)) h⟩

public theorem scan_stable (s : S) (le : n ≤ m) (done : (scan step n s).2 ≠ none) :
    scan step m s = scan step n s := by
  induction n generalizing s m with
  | zero => exact (done rfl).elim
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [scan] at done ⊢
      cases h : step s with
      | inr _ => rfl
      | inl t =>
        simp only [h] at done
        simp only [ih t (Nat.le_of_succ_le_succ le) done]

public theorem length_scan (fuel pc : Nat) (r : Regs) :
    (scan lengthStep fuel (pc, r)).2.getD (.error .exhausted) = execute code fuel pc r := by
  induction fuel generalizing pc r with
  | zero => rfl
  | succ n ih =>
    rw [scan, lengthStep, execute]
    cases code.find? (·.pc == pc) with
    | none => rfl
    | some i =>
      simp only
      rcases i.step r with _ | (⟨pc', r'⟩ | _) <;> first | rfl | exact ih pc' r'

public theorem codec_scan (l : Codec.Layout) (fuel pc : Nat) (r : Codec.Regs) (s : Codec.State) :
    (scan (codecStep l) fuel (pc, r, s)).2.getD (.error .exhausted) =
      Codec.execute Codec.code l fuel pc r s := by
  induction fuel generalizing pc r s with
  | zero => rfl
  | succ n ih =>
    rw [scan, codecStep, Codec.execute]
    cases Codec.code.find? (·.pc == pc) with
    | none => rfl
    | some i =>
      simp only
      rcases i.step l r s with _ | (⟨pc', r', s'⟩ | _) <;> first | rfl | exact ih pc' r' s'

private theorem result_stable (s : S) (le : n ≤ m) (timeout : R)
    (done : (scan step n s).2.getD timeout ≠ timeout) :
    (scan step m s).2.getD timeout = (scan step n s).2.getD timeout := by
  rw [scan_stable step s le (fun h => done (by rw [h]; rfl))]

public theorem length_stable (pc : Nat) (r : Regs) (le : n ≤ m)
    (done : execute code n pc r ≠ .error .exhausted) :
    execute code m pc r = execute code n pc r := by
  simp only [← length_scan] at done ⊢
  exact result_stable _ _ le _ done

public theorem codec_stable (l : Codec.Layout) (pc : Nat) (r : Codec.Regs) (s : Codec.State)
    (le : n ≤ m) (done : Codec.execute Codec.code l n pc r s ≠ .error .exhausted) :
    Codec.execute Codec.code l m pc r s = Codec.execute Codec.code l n pc r s := by
  simp only [← codec_scan] at done ⊢
  exact result_stable _ _ le _ done

public theorem checked_stable (e : Codec.Entry) (l : Codec.Layout) (x : UInt64) (s : Codec.State)
    (le : n ≤ m) (done : Codec.invokeChecked Codec.code e l x s n ≠ .error .exhausted) :
    Codec.invokeChecked Codec.code e l x s m = Codec.invokeChecked Codec.code e l x s n := by
  simp only [Codec.invokeChecked_code, Codec.invoke] at done ⊢
  by_cases valid : l.valid
  · have h : Codec.execute Codec.code l n e.pc (Codec.initial e l x) s ≠ .error .exhausted := by
      intro bad
      apply done
      simp [valid, bad, bind, Except.bind]
    rw [codec_stable l _ _ s le h]
  · simp [valid]; rfl

end Silmaril.Machine.Ghidra.Varint.Monotonicity.Proofs
