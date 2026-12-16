module

public import Silmaril.Formats.Tar.Wire.Pax

namespace Silmaril.Proofs.Formats.Tar.Wire

open Silmaril.Formats.Tar.Wire

private theorem guard_ok (b : Prop) [Decidable b] (x : Unit) :
    (guard b : Option Unit) = some x ↔ b := by
  cases x; by_cases h : b <;> simp [guard, h, failure]

private theorem enclosed (body : List UInt8)
    (space : body.head? = some 32) (lf : body.getLast? = some 10) :
    32 :: body.tail.dropLast ++ [10] = body := by
  obtain ⟨xs, rfl⟩ := List.head?_eq_some_iff.mp space
  have ne : xs ≠ [] := by intro h; simp [h] at lf
  rw [List.getLast?_cons_of_ne_nil ne] at lf
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp lf
  simp

private theorem frame_exact (xs : List UInt8) (n : Nat) (value : List UInt8) :
    let digits := xs.takeWhile PaxRecord.decimal
    let body := (xs.take n).drop digits.length
    let pair := body.tail.dropLast
    let key := pair.takeWhile (· != 61)
    digits.length + 4 ≤ n → body.head? = some 32 → body.getLast? = some 10 →
      pair.drop key.length = 61 :: value → (PaxRecord.mk digits key value).bytes = xs.take n := by
  intro digits body pair key bound space lf eq
  have hk : key ++ 61 :: value = pair := by
    have kk : pair.take key.length = key :=
      (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm
    simpa only [kk, eq] using List.take_append_drop key.length pair
  have hd : (xs.take n).take digits.length = digits := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
    exact (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm
  calc
    _ = digits ++ (32 :: (key ++ 61 :: value) ++ [10]) := by simp [PaxRecord.bytes]
    _ = digits ++ body := by rw [hk]; exact congrArg (digits ++ ·) (enclosed body space lf)
    _ = xs.take n := by
      simpa only [hd] using List.take_append_drop digits.length (xs.take n)

private theorem readMany_exact (limit : Nat) (input : List UInt8) {rs : List PaxRecord}
    (h : PaxRecord.readMany? limit input = some rs) : rs.flatMap PaxRecord.bytes = input := by
  induction limit, input using PaxRecord.readMany?.induct generalizing rs with
  | case1 => simp [PaxRecord.readMany?] at h; simp [h]
  | case2 limit b tail digits ih =>
    rw [PaxRecord.readMany?] at h
    simp only [bind, Option.bind_eq_some_iff, guard_ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨_, _, _, ⟨bound, _⟩, _, ⟨⟨_, space⟩, lf⟩, _, _, h⟩ := h
    split at h
    next value eq =>
      simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨rest, ok, rfl⟩ := h
      rw [List.flatMap_cons, ih ok]
      have pos := Nat.lt_of_lt_of_le (n := 0) (by omega) bound
      rw [frame_exact _ _ _ bound space lf eq, ← List.drop_cons (a := b) pos]
      exact List.take_append_drop _ _
    next => cases h

public theorem pax_exact {payload : List UInt8} {rs : List PaxRecord} (ok : pax? payload = some rs) :
    rs.flatMap PaxRecord.bytes = payload :=
  readMany_exact _ _ ok

end Silmaril.Proofs.Formats.Tar.Wire
