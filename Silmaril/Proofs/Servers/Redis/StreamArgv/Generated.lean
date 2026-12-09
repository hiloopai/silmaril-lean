module

public import Silmaril.Servers.Redis.StreamArgv.Defs
import Silmaril.Servers.Redis.StringArgv.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.StreamArgv.Generated

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.StreamArgv

theorem decode_of_spec {argv : List Bytes} {request : Request}
    (parsed : Generated.Spec argv request) :
    Generated.decode argv = some (.ok request) := by
  cases parsed with
  | bare notNomk noID selected pairs within =>
    simp [Generated.decode, Generated.decodeArgs, Generated.read, Generated.readEntry, selected, noID,
      notNomk,
      StringArgv.pairs_iff.mpr pairs, Nat.not_lt_of_ge within,
      require, Option.elim, bind, Except.bind, pure, Except.pure]
  | nomkstream nomk noGenerated selected pairs within =>
    simp [Generated.decode, Generated.decodeArgs, Generated.read, Generated.readEntry, nomk, selected,
      StringArgv.pairs_iff.mpr pairs, Nat.not_lt_of_ge within,
      require, Option.elim, bind, Except.bind, pure, Except.pure]

theorem legacy_request_disjoint {argv : List Bytes} {request : Request}
    (parsed : StreamArgv.Grammar.Arguments .xadd argv request) :
    ∀ key ms fieldValue more noMkstream,
      request ≠ .generated key ms fieldValue more noMkstream := by
  cases parsed <;> intro key ms fieldValue more noMkstream <;> simp

private theorem keyword_nomkstream_no_ms {word : Bytes} (h : ListArgv.Keyword word "NOMKSTREAM") :
    Generated.milliseconds? word = none := by
  have nomem : (0x2d : UInt8) ∉ word := by
    intro mem
    have mapped := List.mem_map_of_mem
      (f := fun byte : UInt8 => if (0x61 ≤ byte && byte ≤ 0x7a) = true then byte - 0x20 else byte)
      mem
    simp only [show (fun byte : UInt8 => if (0x61 ≤ byte && byte ≤ 0x7a) = true then byte - 0x20 else byte) 0x2d = 0x2d from rfl] at mapped
    change (0x2d : UInt8) ∈ foldName word at mapped
    rw [h] at mapped
    exact absurd mapped (by decide)
  simp [Generated.milliseconds?, List.splitOn_eq_singleton nomem]

private theorem readEntry_ok {payload : List Bytes} {fv : Bytes × Bytes × List (Bytes × Bytes)}
    (h : Generated.readEntry payload = .ok fv) :
    ∃ field value rest fields,
      payload = field :: value :: rest ∧
      StringArgv.Internal.readPairs rest [] = some fields ∧
      payloadSize payload ≤ maxEntryBytes ∧
      fv = (field, value, fields) := by
  simp [Generated.readEntry, require, bind, Except.bind] at h
  match payload, h with
  | field :: value :: rest, h =>
    cases hpairs : StringArgv.Internal.readPairs rest [] with
    | none => simp [hpairs, Option.elim] at h
    | some fields =>
      simp only [hpairs, Option.elim] at h
      by_cases hsize : payloadSize (field :: value :: rest) > maxEntryBytes
      · simp [hsize] at h
      · simp only [hsize, ↓reduceIte, Except.ok.injEq] at h
        exact ⟨field, value, rest, fields, rfl, hpairs, Nat.le_of_not_gt hsize, h.symm⟩

private theorem read_ok {key token : Bytes} {payload : List Bytes} {noMk : Bool} {request : Request}
    (h : Generated.read key token payload noMk = .ok request) :
    ∃ ms field value rest fields,
      Generated.milliseconds? token = some ms ∧
      payload = field :: value :: rest ∧
      StringArgv.Internal.readPairs rest [] = some fields ∧
      payloadSize payload ≤ maxEntryBytes ∧
      request = .generated key ms (field, value) fields noMk := by
  simp [Generated.read, bind, Except.bind, require] at h
  cases hms : Generated.milliseconds? token with
  | none => simp [hms, Option.elim] at h
  | some ms =>
    simp only [hms, Option.elim] at h
    cases hentry : Generated.readEntry payload with
    | error err => simp [hentry] at h
    | ok fv =>
      obtain ⟨field, value, rest, fields, hpay, hpairs, hsize, hfv⟩ := readEntry_ok hentry
      subst hpay; subst hfv
      simp only [hentry] at h
      cases h; exact ⟨ms, field, value, rest, fields, rfl, rfl, hpairs, hsize, rfl⟩

/-- The converse of `decode_of_spec`: any successful generated decode witnesses a `Spec`. -/
theorem spec_of_decode {argv : List Bytes} {request : Request}
    (h : Generated.decode argv = some (.ok request)) : Generated.Spec argv request := by
  simp only [Generated.decode] at h
  match argv with
  | [] => simp [Generated.decodeArgs] at h
  | [_] => simp [Generated.decodeArgs] at h
  | key :: token :: payload =>
    unfold Generated.decodeArgs at h
    by_cases hNomk : ListArgv.Keyword token "NOMKSTREAM"
    · simp only [hNomk, ↓reduceIte] at h
      match payload, h with
      | token' :: payload', h =>
        by_cases hms_some : (Generated.milliseconds? token').isSome = true
        · simp only [hms_some, ↓reduceIte, Option.some.injEq] at h
          obtain ⟨ms, field, value, rest, fields, hms, hpay, hpairs, hsize, hrq⟩ := read_ok h
          subst hrq; subst hpay
          exact .nomkstream hNomk (keyword_nomkstream_no_ms hNomk) hms
            (StringArgv.pairs_iff.mp hpairs) hsize
        · have := Bool.eq_false_iff.mpr hms_some
          simp [this, Bool.false_eq_true] at h
    · by_cases hid : (id? token).isSome = true
      · simp [hNomk, hid] at h
      · have hid_f := Bool.eq_false_iff.mpr hid
        by_cases hms_some : (Generated.milliseconds? token).isSome = true
        · simp only [hNomk, hid_f, hms_some, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          obtain ⟨ms, field, value, rest, fields, hms, hpay, hpairs, hsize, hrq⟩ := read_ok h
          subst hrq; subst hpay
          have hid_none : id? token = none := by
            cases htok : id? token with
            | none => rfl
            | some _ => simp [htok] at hid
          exact .bare hNomk hid_none hms (StringArgv.pairs_iff.mp hpairs) hsize
        · have hms_f := Bool.eq_false_iff.mpr hms_some
          simp [hNomk, hid_f, hms_f, Bool.false_eq_true] at h

/-- The generated decoder agrees exactly with `Generated.Spec` on arbitrary argv. -/
theorem decode_iff (argv : List Bytes) (request : Request) :
    Generated.decode argv = some (.ok request) ↔ Generated.Spec argv request :=
  ⟨spec_of_decode, decode_of_spec⟩

end Silmaril.Proofs.Servers.Redis.StreamArgv.Generated
