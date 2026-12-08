module

public import Silmaril.Formats.Sqlite.Jsonb.Json5.Defs
import Silmaril.Formats.Sqlite.Jsonb.Json.Thms

/-! # Proofs for feature-gated JSON5-to-RFC normalization (`Silmaril.Formats.Sqlite.Jsonb.Json5.Thms`) -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Sqlite.Jsonb.Json5

open Silmaril.Formats
open Silmaril.Formats.Sqlite.Jsonb
open Silmaril.Formats.Sqlite.Jsonb.Json
open Silmaril.Formats.Sqlite.Jsonb.Json5
open Silmaril.Formats.Json (Decimal Units Tree)

theorem textToUnitsJson5_extends_strict {kind : TextKind} {p : Bytes} {u : Units}
    (h : textToUnits? kind p = some u) :
    textToUnitsJson5 kind p = .ok u := by
  cases kind with
  | text =>
    simp only [textToUnits?] at h
    split at h
    · rename_i hv
      simp only [textToUnitsJson5, hv, ↓reduceIte]
      cases hs : String.fromUTF8? p.data with
      | none => simp [hs] at h
      | some s =>
        simp only [hs, Option.map_some, Option.some.injEq] at h
        subst h; rfl
    · cases h
  | textJ =>
    simp only [textToUnits?] at h
    simp only [textToUnitsJson5, h]
  | textRaw =>
    simp only [textToUnits?] at h
    simp only [textToUnitsJson5]
    cases hs : String.fromUTF8? p.data with
    | none => simp [hs] at h
    | some s =>
      simp only [hs, Option.map_some, Option.some.injEq] at h
      subst h; rfl
  | text5 =>
    simp [textToUnits?] at h

mutual
  theorem toJsonTreeJson5_extends_strict :
      ∀ {node : Node} {t : Tree.Rfc},
        toJsonTree? node = some t → toJsonTreeJson5 node = .ok t
    | .null, t, h => by
      simp only [toJsonTree?, Option.some.injEq] at h
      subst h; rfl
    | .bool b, t, h => by
      simp only [toJsonTree?, Option.some.injEq] at h
      subst h; rfl
    | .int p, t, h => by
      simp only [toJsonTree?] at h
      simp only [toJsonTreeJson5]
      cases hd : parseIntDecimal? p with
      | none => simp [hd] at h
      | some d =>
        simp only [hd, Option.map_some, Option.some.injEq] at h
        subst h; rfl
    | .int5 _, _, h => by simp [toJsonTree?] at h
    | .float p, t, h => by
      simp only [toJsonTree?] at h
      simp only [toJsonTreeJson5]
      cases hd : parseFloatDecimal? p with
      | none => simp [hd] at h
      | some d =>
        simp only [hd, Option.map_some, Option.some.injEq] at h
        subst h; rfl
    | .float5 _, _, h => by simp [toJsonTree?] at h
    | .text kind p, t, h => by
      simp only [toJsonTree?] at h
      cases hu : textToUnits? kind p with
      | none => simp [hu] at h
      | some u =>
        simp only [hu, Option.map_some, Option.some.injEq] at h
        subst h
        simp [toJsonTreeJson5, textToUnitsJson5_extends_strict hu]
    | .array items, t, h => by
      simp only [toJsonTree?] at h
      cases hl : toJsonTreeList? items with
      | none => simp [hl] at h
      | some ts =>
        simp only [hl, Option.map_some, Option.some.injEq] at h
        subst h
        simp [toJsonTreeJson5, toJsonTreeJson5List_extends_strict hl]
    | .object members, t, h => by
      simp only [toJsonTree?] at h
      cases hm : toJsonTreeMembers? members with
      | none => simp [hm] at h
      | some ms =>
        simp only [hm, Option.map_some, Option.some.injEq] at h
        subst h
        simp [toJsonTreeJson5, toJsonTreeJson5Members_extends_strict hm]

  theorem toJsonTreeJson5List_extends_strict :
      ∀ {items : List Node} {ts : List Tree.Rfc},
        toJsonTreeList? items = some ts → toJsonTreeJson5List items = .ok ts
    | [], ts, h => by
      simp only [toJsonTreeList?, Option.some.injEq] at h
      subst h; rfl
    | x :: xs, ts, h => by
      simp only [toJsonTreeList?, Bind.bind, Option.bind, Pure.pure] at h
      cases hx : toJsonTree? x with
      | none => simp [hx] at h
      | some t =>
        simp only [hx] at h
        cases hxs : toJsonTreeList? xs with
        | none => simp [hxs] at h
        | some rest =>
          simp only [hxs, Option.some.injEq] at h
          subst h
          simp [toJsonTreeJson5List, toJsonTreeJson5_extends_strict hx,
                toJsonTreeJson5List_extends_strict hxs]
          rfl

  theorem toJsonTreeJson5Members_extends_strict :
      ∀ {members : List (Key × Node)} {ms : List (Units × Tree.Rfc)},
        toJsonTreeMembers? members = some ms → toJsonTreeJson5Members members = .ok ms
    | [], ms, h => by
      simp only [toJsonTreeMembers?, Option.some.injEq] at h
      subst h; rfl
    | (k, v) :: xs, ms, h => by
      simp only [toJsonTreeMembers?, Bind.bind, Option.bind, Pure.pure] at h
      cases hk : textToUnits? k.kind k.payload with
      | none => simp [hk] at h
      | some ku =>
        simp only [hk] at h
        cases hv : toJsonTree? v with
        | none => simp [hv] at h
        | some vt =>
          simp only [hv] at h
          cases hxs : toJsonTreeMembers? xs with
          | none => simp [hxs] at h
          | some rest =>
            simp only [hxs, Option.some.injEq] at h
            subst h
            simp [toJsonTreeJson5Members, textToUnitsJson5_extends_strict hk,
                  toJsonTreeJson5_extends_strict hv, toJsonTreeJson5Members_extends_strict hxs]
            rfl
end

theorem toJsonTreeJson5?_extends_strict {node : Node} {t : Tree.Rfc}
    (h : toJsonTree? node = some t) :
    toJsonTreeJson5? node = some t := by
  simp [toJsonTreeJson5?, toJsonTreeJson5_extends_strict h, Except.toOption]

theorem toJsonTreeJson5_ofJsonTree (t : Tree.Rfc) :
    toJsonTreeJson5 (ofJsonTree t) = .ok t :=
  toJsonTreeJson5_extends_strict (toJsonTree?_ofJsonTree t)

theorem toJsonTreeJson5_strictly_extends :
    ∃ (n : Node) (t : Tree.Rfc), toJsonTree? n = none ∧ toJsonTreeJson5 n = .ok t := by
  refine ⟨.int5 (Bytes.ofList [0x30, 0x78, 0x31, 0x61]), Tree.number ⟨false, 26, 0⟩, rfl, ?_⟩
  simp [toJsonTreeJson5, parseInt5Decimal, Bytes.toList_ofList, parseHexDigitsAux, hexDigitVal?]

theorem int5Overflow_rejected :
    let payload := Bytes.ofList [0x30, 0x78, 0x31, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30,
                                 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30]
    parseInt5Decimal payload = .error (.int5Overflow payload) := by
  simp [parseInt5Decimal, Bytes.toList_ofList, parseHexDigitsAux, hexDigitVal?]

theorem nonRfcFloat5_rejected :
    let payload := Bytes.ofList [0x30, 0x30, 0x2e, 0x35]
    parseFloat5Decimal payload = .error (.nonRfcFloat5 payload) := by
  simp [parseFloat5Decimal, Bytes.toList_ofList, validFloatPayload, validFloatLoop,
        isAsciiDigit, normalizeFloat5Bytes, normalizeFloat5Body]

theorem invalidText5Hex_rejected :
    let payload := Bytes.ofList [0x5c, 0x78, 0x5a, 0x5a]
    decodeText5Units payload = .error (.invalidText5Escape payload) := by
  simp [decodeText5Units, decodeText5UnitsAux, Bytes.toList_ofList, hexDigitVal?]
  rfl

theorem invalidText5NullDigit_rejected :
    let payload := Bytes.ofList [0x5c, 0x30, 0x31]
    decodeText5Units payload = .error (.invalidText5Escape payload) := by
  simp [decodeText5Units, decodeText5UnitsAux, Bytes.toList_ofList, isAsciiDigit]
  rfl

end Silmaril.Proofs.Formats.Sqlite.Jsonb.Json5
