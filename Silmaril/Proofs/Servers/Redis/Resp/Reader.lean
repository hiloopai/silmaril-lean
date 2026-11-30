module

public import Silmaril.Servers.Redis.Resp.Defs
import Silmaril.Servers.Redis.Syntax.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.Resp

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.Resp
open Internal

private theorem bind_ok_iff {α β : Type} {x : Except FramingError α}
    {f : α → Except FramingError β} {result : β} :
    (x >>= f) = .ok result ↔ ∃ a, x = .ok a ∧ f a = .ok result := by
  cases x <;> simp [bind, Except.bind]

private theorem readLiteral_iff (literal bytes rest : Bytes) :
    readLiteral literal bytes = .ok rest ↔ bytes = literal ++ rest := by
  induction literal generalizing bytes with
  | nil => simp [readLiteral]
  | cons expected more ih =>
    cases bytes with
    | nil => simp [readLiteral]
    | cons byte tail =>
      by_cases h : expected = byte
      · subst byte
        simp [readLiteral, ih]
      · simp [readLiteral, h, Ne.symm h]

private theorem readLength_iff (lower upper : Nat) (bytes : Bytes) (n : Nat) (rest : Bytes) :
    readLength lower upper bytes = .ok (n, rest) ↔
      ∃ line, Grammar.LengthLine lower upper line n ∧ bytes = line ++ rest := by
  constructor
  · intro read
    simp only [readLength] at read
    split at read
    · split at read <;> cases read
    split at read
    · cases read
    split at read
    · rename_i nonempty noLeadingZero inRange
      rw [bind_ok_iff] at read
      obtain ⟨tail, htail, equal⟩ := read
      change Except.ok _ = Except.ok _ at equal
      cases equal
      have htail := (readLiteral_iff ..).mp htail
      refine ⟨bytes.takeWhile Grammar.isDigit ++ Grammar.crlf,
        ⟨_, rfl, ⟨nonempty, ?_, List.all_eq_true.mp List.all_takeWhile, rfl⟩,
          inRange.1, inRange.2⟩, ?_⟩
      · intro leadingZero
        exact Decidable.byContradiction fun wrongLength => noLeadingZero ⟨leadingZero, wrongLength⟩
      · rw [List.append_assoc, ← htail, List.takeWhile_append_dropWhile]
    · cases read
  · rintro ⟨_, ⟨digits, rfl, ⟨nonempty, leadingZero, allDigits, rfl⟩, lowerBound, upperBound⟩, rfl⟩
    have stop : ¬ Grammar.isDigit 0x0d := by decide
    simp only [readLength, List.append_assoc, List.takeWhile_append_of_pos allDigits,
      List.dropWhile_append_of_pos allDigits, Grammar.crlf, List.cons_append,
      List.nil_append, List.takeWhile_cons_of_neg stop, List.dropWhile_cons_of_neg stop,
      List.append_nil, nonempty, ite_false]
    rw [ite_eq_right (fun h => h.2 (leadingZero h.1)), ite_eq_left ⟨lowerBound, upperBound⟩,
      bind_ok_iff]
    exact ⟨rest, (readLiteral_iff ..).mpr rfl, rfl⟩

private theorem readBulk_iff {maxBulkLen : Nat} (bytes arg rest : Bytes) :
    readBulkAt maxBulkLen bytes = .ok (arg, rest) ↔
      ∃ wire, Grammar.BulkAt maxBulkLen wire arg ∧ bytes = wire ++ rest := by
  constructor
  · intro read
    simp only [readBulkAt, bind_ok_iff] at read
    obtain ⟨header, hheader, ⟨n, payload⟩, hlength, read⟩ := read
    obtain ⟨tail, htail, equal⟩ := read
    change Except.ok _ = Except.ok _ at equal
    cases equal
    obtain ⟨line, hline, rfl⟩ := (readLength_iff ..).mp hlength
    have hsplit := (readLiteral_iff ..).mp htail
    have hsize : n ≤ payload.length := by
      have h := congrArg List.length hsplit
      simp [Grammar.crlf, List.length_drop] at h
      omega
    have argSize : (payload.take n).length = n := by
      rw [List.length_take, Nat.min_eq_left hsize]
    refine ⟨[0x24] ++ line ++ payload.take n ++ Grammar.crlf,
      ⟨line, by simpa only [argSize] using hline, rfl⟩, ?_⟩
    rw [(readLiteral_iff ..).mp hheader]
    simp only [List.append_assoc]
    rw [← hsplit, List.take_append_drop]
  · rintro ⟨_, ⟨line, hline, rfl⟩, rfl⟩
    simp only [readBulkAt, bind_ok_iff, List.append_assoc]
    refine ⟨_, (readLiteral_iff ..).mpr rfl, (arg.length, arg ++ Grammar.crlf ++ rest), ?_, ?_⟩
    · exact (readLength_iff ..).mpr ⟨line, hline, by simp [List.append_assoc]⟩
    · refine ⟨rest, ?_, ?_⟩
      · rw [List.append_assoc, List.drop_append_length]
        exact (readLiteral_iff ..).mpr rfl
      · simp [List.append_assoc, pure, Except.pure]

private theorem readBulks_sound {maxBulkLen : Nat} (count : Nat) (bytes : Bytes) (acc argv : List Bytes)
    (rest : Bytes) (read : readBulksAt maxBulkLen count bytes acc = .ok (argv, rest)) :
    ∃ wire args, Grammar.BulksAt maxBulkLen wire args ∧ args.length = count ∧
      bytes = wire ++ rest ∧ argv = acc.reverse ++ args := by
  induction count generalizing bytes acc with
  | zero =>
    simp only [readBulksAt, Except.ok.injEq, Prod.mk.injEq] at read
    exact ⟨[], [], .nil, rfl, read.2, by simpa using read.1.symm⟩
  | succ count ih =>
    simp only [readBulksAt, bind_ok_iff] at read
    obtain ⟨⟨arg, tail⟩, bulk, more⟩ := read
    obtain ⟨wire, hwire, rfl⟩ := (readBulk_iff ..).mp bulk
    obtain ⟨body, args, hbody, length, rfl, rfl⟩ := ih tail (arg :: acc) more
    exact ⟨wire ++ body, arg :: args, .cons hwire hbody, by simp [length],
      by rw [List.append_assoc], by simp [List.reverse_cons, List.append_assoc]⟩

private theorem readBulks_complete {maxBulkLen : Nat} {wire : Bytes} {args : List Bytes}
    (h : Grammar.BulksAt maxBulkLen wire args) (rest : Bytes) (acc : List Bytes) :
    readBulksAt maxBulkLen args.length (wire ++ rest) acc = .ok (acc.reverse ++ args, rest) := by
  induction h generalizing acc with
  | nil => simp [readBulksAt]
  | @cons first body arg args hfirst _ ih =>
    simp only [List.length_cons, readBulksAt, List.append_assoc, bind_ok_iff]
    refine ⟨(arg, body ++ rest), (readBulk_iff ..).mpr ⟨first, hfirst, rfl⟩, ?_⟩
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ih (arg :: acc)

theorem readFrameAt_iff (maxBulkLen : Nat) (bytes : Bytes) (argv : List Bytes) (rest : Bytes) :
    readFrameAt maxBulkLen bytes = .ok (argv, rest) ↔ ∃ wire, FrameAt maxBulkLen wire argv ∧ bytes = wire ++ rest := by
  constructor
  · intro read
    simp only [readFrameAt, bind_ok_iff] at read
    obtain ⟨header, hheader, ⟨count, body⟩, hcount, hbody⟩ := read
    obtain ⟨line, hline, rfl⟩ := (readLength_iff ..).mp hcount
    obtain ⟨wire, args, hwire, rfl, rfl, argsEq⟩ := readBulks_sound _ _ _ _ _ hbody
    simp at argsEq
    subst argv
    rw [(readLiteral_iff ..).mp hheader]
    exact ⟨[0x2a] ++ line ++ wire, ⟨line, wire, hline, hwire, rfl⟩, by
      simp only [List.append_assoc]⟩
  · rintro ⟨_, ⟨line, body, hline, hbody, rfl⟩, rfl⟩
    simp only [readFrameAt, bind_ok_iff, List.append_assoc]
    refine ⟨_, (readLiteral_iff ..).mpr rfl, (argv.length, body ++ rest),
      (readLength_iff ..).mpr ⟨line, hline, rfl⟩, ?_⟩
    simpa using readBulks_complete hbody rest []

theorem parseFrame_iff (bytes : Bytes) (argv : List Bytes) (rest : Bytes) :
    parseFrame? bytes = some (argv, rest) ↔ ∃ wire, Frame wire argv ∧ bytes = wire ++ rest := by
  rw [← readFrameAt_iff]
  unfold parseFrame?
  cases h : readFrameAt maxBulkLength bytes <;> simp [Except.toOption, readFrame, h]

theorem parseRequest_iff (bytes : Bytes) (command : Command) :
    parseRequest bytes = .ok command ↔ Request bytes command := by
  constructor
  · intro read
    unfold parseRequest at read
    split at read
    · cases read
    · rename_i argv hframe
      obtain ⟨wire, frame, rfl⟩ := (parseFrame_iff ..).mp hframe
      simp only [List.append_nil] at *
      refine ⟨argv, frame, (Syntax.parse_iff ..).mp ?_⟩
      cases h : Syntax.parse argv with
      | error => simp [h, Except.mapError] at read
      | ok => simpa [h, Except.mapError] using read
    · cases read
  · rintro ⟨argv, frame, parsed⟩
    have read := (parseFrame_iff bytes argv []).mpr ⟨bytes, frame, by simp⟩
    simp [parseRequest, read, (Syntax.parse_iff ..).mpr parsed, Except.mapError]

end Silmaril.Proofs.Servers.Redis.Resp
