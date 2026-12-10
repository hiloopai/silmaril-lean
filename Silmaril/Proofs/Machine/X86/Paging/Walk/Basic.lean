module

public import Silmaril.Machine.X86.Paging.Walk.Defs
import Silmaril.Machine.X86.Paging.Codec.Thms

public section

namespace Silmaril.Proofs.Machine.X86.Paging.Walk

open Silmaril.Machine.X86.Paging

variable {p : Profile} {read : Read p} {a : Physical p} {n : Nat}

theorem fetch_iff (e : Entry p n) : fetch read n a = .ok e ↔ Holds read a e := by
  unfold fetch Holds
  cases read a with
  | none => simp
  | some w =>
    simp only [Option.some.injEq, exists_eq_left', ← Codec.decode_ok_iff]
    cases Codec.decode p n w <;> simp [Except.mapError]

theorem lookup_unfold (read : Read p) (w : BitVec 64) (n : Nat) (root : Table p) :
    lookup w (unfoldTable read n root) = (walkFrom read w n root).toOption := by
  induction n generalizing root with
  | zero =>
    rw [lookup.eq_def, walkFrom.eq_def]
    simp only [unfoldTable]
    cases fetch read 0 (slot root (digit w 0)) with
    | error _ => rfl
    | ok e => cases e <;> rfl
  | succ n ih =>
    rw [lookup.eq_def, walkFrom.eq_def]
    simp only [unfoldTable]
    cases fetch read (n + 1) (slot root (digit w (n + 1))) with
    | error _ => rfl
    | ok e =>
      cases e with
      | absent => rfl
      | page _ => rfl
      | table f next =>
        simp only [ih]
        cases walkFrom read w n next <;> rfl

theorem stored_eq {b : Branch p n} (h : Stored read a b)
    (root : Table p) (i : Index) (ha : slot root i = a) :
    unfoldTable read n root i = b := by
  induction h generalizing root i with
  | @absent k _ h => cases k <;> simp [unfoldTable, ha, (fetch_iff _).mpr h]
  | @page k _ _ h => cases k <;> simp [unfoldTable, ha, (fetch_iff _).mpr h]
  | link h _ ih =>
    simp only [unfoldTable, ha, (fetch_iff _).mpr h]
    exact congrArg (Branch.link _) (funext fun j => ih j _ j rfl)

theorem stored_fault {b : Branch p n} (h : Stored read a b)
    (root : Table p) (w : BitVec 64) (ha : slot root (digit w n) = a)
    {err : Fault p} (he : walkFrom read w n root = .error err) :
    err.cause = .notPresent ∧ err.level ≤ n := by
  induction h generalizing root with
  | absent h =>
    rw [walkFrom.eq_def] at he
    simp only [ha, (fetch_iff _).mpr h, Except.error.injEq] at he
    cases he
    exact ⟨rfl, Nat.le_refl _⟩
  | page h =>
    rw [walkFrom.eq_def] at he
    simp [ha, (fetch_iff _).mpr h] at he
  | @link k _ _ next _ h _ ih =>
    rw [walkFrom.eq_def] at he
    simp only [ha, (fetch_iff _).mpr h] at he
    cases ht : walkFrom read w k next with
    | ok _ => simp [ht, Except.map] at he
    | error e =>
      simp only [ht, Except.map, Except.error.injEq] at he
      subst e
      obtain ⟨cause, level⟩ := ih (digit w k) next rfl ht
      exact ⟨cause, Nat.le_succ_of_le level⟩

end Silmaril.Proofs.Machine.X86.Paging.Walk
