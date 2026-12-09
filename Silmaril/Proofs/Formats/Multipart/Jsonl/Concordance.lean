module

public import Silmaril.Formats.Multipart.Jsonl.Concordance.Defs

@[expose] public section
namespace Silmaril.Proofs.Formats.Multipart.Jsonl

open Silmaril.Formats.Multipart.Jsonl
open Silmaril.Formats.JsonLines.Records (Line linesLoop blank)

theorem coversAppend {start mid stop : Nat} {s t p q : List UInt8}
    (left : Covers start mid s p) (right : Covers mid stop t q) :
    Covers start stop (s ++ t) (p ++ q) :=
  ⟨by rw [List.length_append, ← Nat.add_assoc, left.length_eq, right.length_eq],
    congrArg₂ List.append left.bytes_eq right.bytes_eq⟩

private theorem linesText (text tail : List UInt8) (item start : Nat) (cur : List UInt8)
    (acc : List Line) (h : (10 : UInt8) ∉ text) :
    linesLoop (text ++ tail) item start cur acc =
      linesLoop tail item start (text.reverse ++ cur) acc := by
  induction text generalizing cur with
  | nil => rfl
  | cons b bs ih =>
    rw [List.mem_cons, not_or] at h
    have hb : (b == (10 : UInt8)) = false := beq_eq_false_iff_ne.mpr (Ne.symm h.1)
    simpa [linesLoop, hb, List.reverse_cons, List.append_assoc] using ih (b :: cur) h.2

private theorem linesAcc (wire : List UInt8) (item start : Nat) (cur : List UInt8)
    (acc extra : List Line) :
    linesLoop wire item start cur (acc ++ extra) =
      extra.reverse ++ linesLoop wire item start cur acc := by
  induction wire generalizing item start cur acc with
  | nil =>
    simpa only [linesLoop, List.cons_append] using
      List.reverse_append (as := (⟨item, start, cur.reverse, false⟩ : Line) :: acc) (bs := extra)
  | cons b bs ih =>
    by_cases h : (b == (10 : UInt8)) = true
    · simp only [linesLoop, h, ite_true]
      exact ih _ _ _ (_ :: acc)
    · simp only [linesLoop, h]
      exact ih _ _ _ acc

private theorem parseAcc (lines : List Line) (acc extra : List Record) :
    parse.go lines (acc ++ extra) = (parse.go lines acc).map (extra.reverse ++ ·) := by
  induction lines generalizing acc with
  | nil => simp [parse.go, List.reverse_append, Except.map]
  | cons l ls ih =>
    by_cases h : blank l.content = true
    · simp [parse.go, h, Except.map]
    · cases d : Silmaril.Formats.JsonWire.parse? (Silmaril.Formats.Bytes.ofList l.content) with
      | none => simp [parse.go, h, d, Except.map]
      | some value =>
        simp only [parse.go, h, d]
        exact ih (_ :: acc)

theorem prefixRow {item start len : Nat} {text : List UInt8}
    {value : Silmaril.Formats.JsonWire.Ast}
    (size : text.length = len) (noLf : (10 : UInt8) ∉ text) (nonblank : blank text = false)
    (decoded : Silmaril.Formats.JsonWire.parse? (Silmaril.Formats.Bytes.ofList text) = some value) :
    Prefix item start (item + 1) (start + len + 1) (text ++ [10])
      [⟨⟨item⟩, ⟨⟨start⟩, len⟩, true, value⟩] := by
  intro tail
  unfold parse frames
  rw [List.append_assoc, linesText _ _ _ _ _ _ noLf]
  rw [show [10] ++ tail = 10 :: tail from rfl, linesLoop]
  simp only [List.append_nil, List.reverse_reverse, beq_self_eq_true, ite_true,
    List.length_reverse, size]
  let line : Line := ⟨item, start, text, true⟩
  rw [show linesLoop tail (item + 1) (start + len + 1) [] [line] =
    [line] ++ linesLoop tail (item + 1) (start + len + 1) [] [] from
    linesAcc tail _ _ [] [] [line]]
  simp only [List.singleton_append, List.filter_cons, line,
    Bool.true_or, ite_true, parse.go, nonblank, Bool.false_eq_true,
    ite_false, decoded, size]
  exact parseAcc _ [] [_]

theorem finalRow {item start len : Nat} {text : List UInt8}
    {value : Silmaril.Formats.JsonWire.Ast}
    (size : text.length = len) (noLf : (10 : UInt8) ∉ text) (nonblank : blank text = false)
    (decoded : Silmaril.Formats.JsonWire.parse? (Silmaril.Formats.Bytes.ofList text) = some value) :
    parse ⟨item⟩ ⟨start⟩ text = .ok [⟨⟨item⟩, ⟨⟨start⟩, len⟩, false, value⟩] := by
  have nonempty : text.isEmpty = false := by
    cases text with
    | nil => contradiction
    | cons => rfl
  unfold parse frames
  rw [← List.append_nil text, linesText _ _ _ _ _ _ noLf]
  simp [linesLoop, parse.go, nonempty, nonblank, decoded, size]

theorem prefixAppend {i j k a b c : Nat} {s t : List UInt8} {p q : List Record}
    (left : Prefix i a j b s p) (right : Prefix j b k c t q) :
    Prefix i a k c (s ++ t) (p ++ q) := by
  intro tail
  rw [List.append_assoc, left, right]
  cases parse ⟨k⟩ ⟨c⟩ tail <;> simp [Except.map, List.append_assoc]

theorem prefixFinish {i j a b : Nat} {s t : List UInt8} {p q : List Record}
    (left : Prefix i a j b s p) (right : parse ⟨j⟩ ⟨b⟩ t = .ok q) :
    parse ⟨i⟩ ⟨a⟩ (s ++ t) = .ok (p ++ q) := by rw [left t, right, Except.map]

theorem prefixAtEof {i j a b : Nat} {wire : List UInt8} {records : List Record}
    (h : Prefix i a j b wire records) : parse ⟨i⟩ ⟨a⟩ wire = .ok records := by
  simpa [show parse ⟨j⟩ ⟨b⟩ [] = .ok [] from rfl, Except.map] using h []

end Silmaril.Proofs.Formats.Multipart.Jsonl
