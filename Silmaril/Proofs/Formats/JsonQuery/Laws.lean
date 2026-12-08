module

public import Silmaril.Formats.JsonQuery.Defs
public import Silmaril.Formats.JsonWire.Encoding.Thms
public import Silmaril.Formats.JsonWire.Path.Thms
public import Silmaril.Formats.JsonPathProfile.Thms
public import Silmaril.Formats.JsonPointer.Thms
public import Silmaril.Formats.Jq.Thms

/-!
# Proofs for `Silmaril.Formats.JsonQuery`

Proves:
1. Lossless isomorphism between `JsonWire.Ast JsonWire.Decimal` and `Json.Tree.Rfc`,
   and RFC 6901 resolution commutation across `wireAstToTree`.
2. `AlignedCarrier` and `LawfulJsonCarrier` instances for `Lean.Json`, `Json.Tree.Rfc`,
   and `JsonWire.Ast JsonWire.Decimal`.
3. Canonical decimal array-index round-trip `parseArrayToken_natToDecimalToken`.
4. Scalar-Unicode UTF-16 ↔ `String` key correspondence (`unitsToStringLossy_eq_iff_of_scalarUnicode`).
5. Cross-query correspondence:
   * RFC 6901 ↔ `jq` on aligned carriers (unique object keys & in-bounds array indices).
   * `JsonWire.Path` ↔ RFC 6901 ↔ `jq` three-way agreement on scalar-Unicode `JsonWire.Ast`.
   * `JsonPathProfile.resolve` (including from-end `$[#-d]` / `$[-d]`) → `jq` agreement.
6. Encode/decode/query correspondence on RFC 8259 bytes via `JsonWire.parse_encode`.
-/

@[expose] public section

namespace Silmaril.Proofs.Formats.JsonQuery

open Silmaril.Formats
open Silmaril.Formats.JsonQuery

/-! ## 1. Lossless isomorphism `JsonWire.Ast` ↔ `Json.Tree.Rfc` -/

theorem jsonDecimalToWire_wireDecimalToJson (d : JsonWire.Decimal) :
    jsonDecimalToWire (wireDecimalToJson d) = d := by
  cases d; rfl

theorem wireDecimalToJson_jsonDecimalToWire (d : Json.Decimal) :
    wireDecimalToJson (jsonDecimalToWire d) = d := by
  cases d; rfl

theorem jsonAtomToWire_wireAtomToJson (a : JsonWire.Atom JsonWire.Decimal) :
    jsonAtomToWire (wireAtomToJson a) = a := by
  cases a with
  | bool _ => rfl
  | string _ => rfl
  | number d => simp [wireAtomToJson, jsonAtomToWire, jsonDecimalToWire_wireDecimalToJson]

theorem wireAtomToJson_jsonAtomToWire (a : Json.Atom Json.Decimal) :
    wireAtomToJson (jsonAtomToWire a) = a := by
  cases a with
  | bool _ => rfl
  | string _ => rfl
  | number d => simp [wireAtomToJson, jsonAtomToWire, wireDecimalToJson_jsonDecimalToWire]

theorem jsonScalarToWire_wireScalarToJson (s : JsonWire.Scalar JsonWire.Decimal) :
    jsonScalarToWire (wireScalarToJson s) = s := by
  cases s with
  | none => rfl
  | some a => simp [wireScalarToJson, jsonScalarToWire, jsonAtomToWire_wireAtomToJson]

theorem wireScalarToJson_jsonScalarToWire (s : Json.Scalar Json.Decimal) :
    wireScalarToJson (jsonScalarToWire s) = s := by
  cases s with
  | none => rfl
  | some a => simp [wireScalarToJson, jsonScalarToWire, wireAtomToJson_jsonAtomToWire]

mutual
  theorem treeToWireAst_wireAstToTree :
      (a : JsonWire.Ast JsonWire.Decimal) → treeToWireAst (wireAstToTree a) = a
    | .scalar s => by simp [wireAstToTree, treeToWireAst, jsonScalarToWire_wireScalarToJson]
    | .list xs => by simp [wireAstToTree, treeToWireAst, treeArrayToWire_wireArrayToTree xs]
    | .map xs => by simp [wireAstToTree, treeToWireAst, treeObjectToWire_wireObjectToTree xs]

  theorem treeArrayToWire_wireArrayToTree :
      (xs : JsonWire.Syn JsonWire.Decimal .arr) → treeArrayToWire (wireArrayToTree xs) = xs
    | .nil => by simp [wireArrayToTree, treeArrayToWire]
    | .cons x xs => by
      simp [wireArrayToTree, treeArrayToWire, treeToWireAst_wireAstToTree x,
        treeArrayToWire_wireArrayToTree xs]

  theorem treeObjectToWire_wireObjectToTree :
      (xs : JsonWire.Syn JsonWire.Decimal .obj) → treeObjectToWire (wireObjectToTree xs) = xs
    | .objNil => by simp [wireObjectToTree, treeObjectToWire]
    | .objCons k v xs => by
      simp [wireObjectToTree, treeObjectToWire, treeToWireAst_wireAstToTree v,
        treeObjectToWire_wireObjectToTree xs]
end

mutual
  theorem wireAstToTree_treeToWireAst :
      (t : Json.Tree.Rfc) → wireAstToTree (treeToWireAst t) = t
    | .scalar s => by simp [treeToWireAst, wireAstToTree, wireScalarToJson_jsonScalarToWire]
    | .array xs => by simp [treeToWireAst, wireAstToTree, wireArrayToTree_treeArrayToWire xs]
    | .object xs => by simp [treeToWireAst, wireAstToTree, wireObjectToTree_treeObjectToWire xs]

  theorem wireArrayToTree_treeArrayToWire :
      (xs : List Json.Tree.Rfc) → wireArrayToTree (treeArrayToWire xs) = xs
    | [] => by simp [treeArrayToWire, wireArrayToTree]
    | x :: xs => by
      simp [treeArrayToWire, wireArrayToTree, wireAstToTree_treeToWireAst x,
        wireArrayToTree_treeArrayToWire xs]

  theorem wireObjectToTree_treeObjectToWire :
      (xs : List (Json.Units × Json.Tree.Rfc)) → wireObjectToTree (treeObjectToWire xs) = xs
    | [] => by simp [treeObjectToWire, wireObjectToTree]
    | (k, v) :: xs => by
      simp [treeObjectToWire, wireObjectToTree, wireAstToTree_treeToWireAst v,
        wireObjectToTree_treeObjectToWire xs]
end

/-! ## 2. `wireAstToTree` commutes with RFC 6901 resolution -/

private theorem wireArrayToTree_eq_map :
    (xs : JsonWire.Syn JsonWire.Decimal .arr) →
      wireArrayToTree xs = xs.toList.map wireAstToTree
  | .nil => by simp [wireArrayToTree]
  | .cons x xs => by simp [wireArrayToTree, wireArrayToTree_eq_map xs]

private theorem wireObjectToTree_eq_map :
    (xs : JsonWire.Syn JsonWire.Decimal .obj) →
      wireObjectToTree xs = xs.toEntries.map (fun (k, v) => (k, wireAstToTree v))
  | .objNil => by simp [wireObjectToTree]
  | .objCons k v xs => by simp [wireObjectToTree, wireObjectToTree_eq_map xs]

private theorem lookupMembers_map_val {A B : Type} (f : A → B)
    (ms : List (String × A)) (key : String) :
    JsonPointer.lookupMembers (ms.map fun (k, v) => (k, f v)) key =
      match JsonPointer.lookupMembers ms key with
      | .unique v => .unique (f v)
      | .duplicate c => .duplicate c
      | .missing => .missing := by
  unfold JsonPointer.lookupMembers
  have hfilt :
      (ms.map fun (k, v) => (k, f v)).filter (fun p => p.1 == key) =
        (ms.filter (fun p => p.1 == key)).map (fun (k, v) => (k, f v)) := by
    induction ms with
    | nil => rfl
    | cons p ps ih =>
      rcases p with ⟨k, v⟩
      by_cases hk : (k == key) = true <;> simp [hk, ih]
  rw [hfilt]
  cases h : ms.filter (fun p => p.1 == key) with
  | nil => rfl
  | cons p ps =>
    cases ps with
    | nil => rfl
    | cons q qs => simp

theorem resolveStep_wireAstToTree (step : Nat) (a : JsonWire.Ast JsonWire.Decimal) (tok : String) :
    JsonPointer.resolveStep step (wireAstToTree a) tok =
      (JsonPointer.resolveStep step a tok).map wireAstToTree := by
  cases a with
  | scalar s =>
    simp [wireAstToTree, JsonPointer.resolveStep, JsonPointer.JsonPointerView.view, Except.map]
  | list xs =>
    simp only [wireAstToTree, JsonPointer.resolveStep, JsonPointer.JsonPointerView.view,
      wireArrayToTree_eq_map]
    cases JsonPointer.parseArrayToken tok with
    | error e => rfl
    | ok t =>
      cases t with
      | afterLast => rfl
      | index idx =>
        by_cases hlt : idx < xs.toList.length
        · simp [hlt, Except.map]
        · simp [hlt, Except.map]
  | map entries =>
    simp only [wireAstToTree, JsonPointer.resolveStep, JsonPointer.JsonPointerView.view,
      wireObjectToTree_eq_map]
    have hmap :
        ((entries.toEntries.map fun (k, v) => (k, wireAstToTree v)).map
          fun (k, v) => (Jq.unitsToStringLossy k, v)) =
        ((entries.toEntries.map fun (k, v) => (Jq.unitsToStringLossy k, v)).map
          fun (k, v) => (k, wireAstToTree v)) := by
      simp only [List.map_map]; rfl
    rw [hmap, lookupMembers_map_val]
    cases JsonPointer.lookupMembers
        (entries.toEntries.map fun (k, v) => (Jq.unitsToStringLossy k, v)) tok <;>
      rfl

theorem resolveAux_wireAstToTree (toks : List String) (step : Nat)
    (a : JsonWire.Ast JsonWire.Decimal) :
    JsonPointer.resolveAux step (wireAstToTree a) toks =
      (JsonPointer.resolveAux step a toks).map wireAstToTree := by
  induction toks generalizing step a with
  | nil => rfl
  | cons tok rest ih =>
    simp only [JsonPointer.resolveAux, bind, Except.bind, resolveStep_wireAstToTree]
    cases JsonPointer.resolveStep step a tok with
    | error e => rfl
    | ok next => exact ih (step + 1) next

theorem resolve_wireAstToTree (a : JsonWire.Ast JsonWire.Decimal) (ptr : JsonPointer.JsonPointer) :
    JsonPointer.resolve (wireAstToTree a) ptr =
      (JsonPointer.resolve a ptr).map wireAstToTree :=
  resolveAux_wireAstToTree ptr.tokens 0 a

/-! ## 3. `AlignedCarrier` and `LawfulJsonCarrier` instances -/

theorem wireListOfList_toList {N : Type} (xs : List (JsonWire.Ast N)) :
    (wireListOfList xs).toList = xs := by
  induction xs with
  | nil => simp [wireListOfList]
  | cons x xs ih => simp [wireListOfList, ih]

theorem alignedCarrier_leanJson : AlignedCarrier Lean.Json where
  view_object_iff v ms := by
    cases v <;> simp [JsonPointer.JsonPointerView.view, Jq.JsonCarrier.view]
  view_array_iff v xs := by
    cases v <;> simp [JsonPointer.JsonPointerView.view, Jq.JsonCarrier.view]

theorem alignedCarrier_jsonTreeRfc : AlignedCarrier Json.Tree.Rfc where
  view_object_iff v ms := by
    cases v with
    | scalar s => cases s with
      | none => simp [JsonPointer.JsonPointerView.view, Jq.JsonCarrier.view]
      | some a => cases a <;> simp [JsonPointer.JsonPointerView.view, Jq.JsonCarrier.view]
    | array _ => simp [JsonPointer.JsonPointerView.view, Jq.JsonCarrier.view]
    | object _ => simp [JsonPointer.JsonPointerView.view, Jq.JsonCarrier.view]
  view_array_iff v xs := by
    cases v with
    | scalar s => cases s with
      | none => simp [JsonPointer.JsonPointerView.view, Jq.JsonCarrier.view]
      | some a => cases a <;> simp [JsonPointer.JsonPointerView.view, Jq.JsonCarrier.view]
    | array ys =>
      simp [JsonPointer.JsonPointerView.view, Jq.JsonCarrier.view]
      constructor
      · intro h; subst h; rfl
      · intro h; exact Array.ext' h
    | object _ => simp [JsonPointer.JsonPointerView.view, Jq.JsonCarrier.view]

theorem alignedCarrier_jsonWireAst : AlignedCarrier (JsonWire.Ast JsonWire.Decimal) where
  view_object_iff v ms := by
    cases v with
    | scalar s => cases s with
      | none => simp [JsonPointer.JsonPointerView.view, Jq.JsonCarrier.view]
      | some a => cases a <;> simp [JsonPointer.JsonPointerView.view, Jq.JsonCarrier.view]
    | list _ => simp [JsonPointer.JsonPointerView.view, Jq.JsonCarrier.view]
    | map _ => simp [JsonPointer.JsonPointerView.view, Jq.JsonCarrier.view]
  view_array_iff v xs := by
    cases v with
    | scalar s => cases s with
      | none => simp [JsonPointer.JsonPointerView.view, Jq.JsonCarrier.view]
      | some a => cases a <;> simp [JsonPointer.JsonPointerView.view, Jq.JsonCarrier.view]
    | list ys =>
      simp [JsonPointer.JsonPointerView.view, Jq.JsonCarrier.view]
      constructor
      · intro h; subst h; rfl
      · intro h; exact Array.ext' h
    | map _ => simp [JsonPointer.JsonPointerView.view, Jq.JsonCarrier.view]

local instance : AlignedCarrier (JsonWire.Ast JsonWire.Decimal) := alignedCarrier_jsonWireAst

private theorem unitsToStringLossy_go_charUnits_append (c : Char) (rest : JsonWire.Units) :
    Jq.unitsToStringLossy.go (JsonWire.charUnits c ++ rest) =
      c :: Jq.unitsToStringLossy.go rest := by
  have valid : Char.isValidCharNat c.toNat := c.valid
  unfold JsonWire.charUnits
  split
  · rename_i bmp
    have unit : (UInt16.ofNat c.toNat).toNat = c.toNat := UInt16.toNat_ofNat_of_lt' bmp
    have hhi : ¬ (0xD800 ≤ c.toNat ∧ c.toNat ≤ 0xDBFF) := by omega
    have hlo : ¬ (0xDC00 ≤ c.toNat ∧ c.toNat ≤ 0xDFFF) := by omega
    cases rest <;>
      simp [Jq.unitsToStringLossy.go, unit, hhi, hlo]
  · rename_i supp
    let offset := c.toNat - 0x10000
    have offsetBound : offset < 0x100000 := by dsimp [offset]; omega
    have hhiNat : (UInt16.ofNat (0xD800 + offset / 0x400)).toNat = 0xD800 + offset / 0x400 :=
      UInt16.toNat_ofNat_of_lt' (by change _ < 65536; omega)
    have hloNat : (UInt16.ofNat (0xDC00 + offset % 0x400)).toNat = 0xDC00 + offset % 0x400 :=
      UInt16.toNat_ofNat_of_lt' (by change _ < 65536; omega)
    have hhiB : (decide (0xD800 ≤ (UInt16.ofNat (0xD800 + offset / 0x400)).toNat) &&
        decide ((UInt16.ofNat (0xD800 + offset / 0x400)).toNat ≤ 0xDBFF)) = true := by
      rw [hhiNat]; simp [show 0xD800 ≤ 0xD800 + offset / 0x400 by omega,
        show 0xD800 + offset / 0x400 ≤ 0xDBFF by omega]
    have hloB : (decide (0xDC00 ≤ (UInt16.ofNat (0xDC00 + offset % 0x400)).toNat) &&
        decide ((UInt16.ofNat (0xDC00 + offset % 0x400)).toNat ≤ 0xDFFF)) = true := by
      rw [hloNat]; simp [show 0xDC00 ≤ 0xDC00 + offset % 0x400 by omega,
        show 0xDC00 + offset % 0x400 ≤ 0xDFFF by omega]
    have hrec : 0x10000 + ((UInt16.ofNat (0xD800 + offset / 0x400)).toNat - 0xD800) * 0x400 +
        (UInt16.ofNat (0xDC00 + offset % 0x400)).toNat - 0xDC00 = c.toNat := by
      rw [hhiNat, hloNat]; dsimp [offset]; omega
    change Jq.unitsToStringLossy.go (UInt16.ofNat (0xD800 + offset / 0x400) ::
      UInt16.ofNat (0xDC00 + offset % 0x400) :: rest) = _
    rw [Jq.unitsToStringLossy.go.eq_2]
    simp only [hhiB, hloB, ↓reduceIte, hrec, Char.ofNat_toNat]

private theorem unitsToStringLossy_go_flatMap (cs : List Char) :
    Jq.unitsToStringLossy.go (cs.flatMap JsonWire.charUnits) = cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.flatMap_cons, unitsToStringLossy_go_charUnits_append, ih]

theorem unitsToStringLossy_stringUnits (s : String) :
    Jq.unitsToStringLossy (JsonWire.stringUnits s) = s := by
  dsimp only [Jq.unitsToStringLossy, JsonWire.stringUnits]
  rw [unitsToStringLossy_go_flatMap, String.ofList_toList]

theorem lawfulJsonCarrier_jsonWireAst : Jq.LawfulJsonCarrier (JsonWire.Ast JsonWire.Decimal) where
  view_mkNull := rfl
  view_mkBool _ := rfl
  view_mkString s := by
    simp only [Jq.JsonCarrier.view, Jq.JsonCarrier.mkString, unitsToStringLossy_stringUnits]
  view_mkArray xs := by
    simp [Jq.JsonCarrier.view, Jq.JsonCarrier.mkArray, wireListOfList_toList]

/-! ## 4. Canonical decimal array-index token round-trip -/

private theorem decimalDigitChar_spec {d : Nat} (hd : d < 10) :
    '0' ≤ decimalDigitChar d ∧ decimalDigitChar d ≤ '9' ∧
    (decimalDigitChar d).toNat - '0'.toNat = d := by
  have hcases :
      d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨
      d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem decimalDigitChar_pos_ge_one {d : Nat} (h1 : 1 ≤ d) (h10 : d < 10) :
    '1' ≤ decimalDigitChar d := by
  have hcases :
      d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨
      d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem parseDigitsAux_append (acc : Nat) (xs ys : List Char) (v : Nat)
    (hx : JsonPointer.parseDigitsAux acc xs = .ok v) :
    JsonPointer.parseDigitsAux acc (xs ++ ys) = JsonPointer.parseDigitsAux v ys := by
  induction xs generalizing acc with
  | nil =>
    simp [JsonPointer.parseDigitsAux] at hx
    subst hx
    rfl
  | cons c rest ih =>
    simp only [JsonPointer.parseDigitsAux] at hx
    split at hx
    · rename_i hdigit
      simp only [List.cons_append, JsonPointer.parseDigitsAux, hdigit, ↓reduceIte]
      exact ih _ hx
    · cases hx

private theorem posDecimalDigitsAux_spec :
    ∀ (n : Nat) (acc : List Char), 0 < n →
      ∃ (c : Char) (rest : List Char),
        posDecimalDigitsAux n acc = c :: rest ∧
        (acc = [] →
          '1' ≤ c ∧ c ≤ '9' ∧
          JsonPointer.parseDigitsAux (c.toNat - '0'.toNat) rest = .ok n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc hpos
    cases n with
    | zero => omega
    | succ m =>
      unfold posDecimalDigitsAux
      by_cases hlt : m + 1 < 10
      · have hdiv : (m + 1) / 10 = 0 := Nat.div_eq_of_lt hlt
        have hmod : (m + 1) % 10 = m + 1 := Nat.mod_eq_of_lt hlt
        rw [hdiv, hmod]
        unfold posDecimalDigitsAux
        refine ⟨decimalDigitChar (m + 1), acc, rfl, ?_⟩
        intro hacc
        subst hacc
        obtain ⟨_, hl9, hval⟩ := decimalDigitChar_spec hlt
        refine ⟨decimalDigitChar_pos_ge_one (by omega) hlt, hl9, ?_⟩
        simpa [JsonPointer.parseDigitsAux] using hval
      · have hq_pos : (m + 1) / 10 > 0 := by omega
        have hq_lt : (m + 1) / 10 < m + 1 := Nat.div_lt_self (by omega) (by omega)
        have hrem : (m + 1) % 10 < 10 := Nat.mod_lt _ (by omega)
        obtain ⟨c0, r0, h0, h0spec⟩ := ih ((m + 1) / 10) hq_lt [] hq_pos
        have hshift : ∀ (k : Nat) (a b : List Char),
            posDecimalDigitsAux k (a ++ b) = posDecimalDigitsAux k a ++ b := by
          intro k
          induction k using Nat.strongRecOn with
          | ind k ihk =>
            intro a b
            cases k with
            | zero => simp [posDecimalDigitsAux]
            | succ j =>
              unfold posDecimalDigitsAux
              have hlt' : (j + 1) / 10 < j + 1 := Nat.div_lt_self (by omega) (by omega)
              have := ihk ((j + 1) / 10) hlt' (decimalDigitChar ((j + 1) % 10) :: a) b
              simpa [List.cons_append] using this
        have heq : posDecimalDigitsAux ((m + 1) / 10) (decimalDigitChar ((m + 1) % 10) :: acc) =
            posDecimalDigitsAux ((m + 1) / 10) [] ++ (decimalDigitChar ((m + 1) % 10) :: acc) := by
          simpa using hshift ((m + 1) / 10) [] (decimalDigitChar ((m + 1) % 10) :: acc)
        rw [heq, h0]
        refine ⟨c0, r0 ++ (decimalDigitChar ((m + 1) % 10) :: acc), rfl, ?_⟩
        intro hacc
        subst hacc
        obtain ⟨hc1, hc9, hparse⟩ := h0spec rfl
        refine ⟨hc1, hc9, ?_⟩
        rw [parseDigitsAux_append _ r0 _ _ hparse]
        obtain ⟨hge0, hle9, hval⟩ := decimalDigitChar_spec hrem
        have h1 : decide ('0' ≤ decimalDigitChar ((m + 1) % 10)) = true := decide_eq_true hge0
        have h2 : decide (decimalDigitChar ((m + 1) % 10) ≤ '9') = true := decide_eq_true hle9
        simp only [JsonPointer.parseDigitsAux, h1, h2, Bool.and_self, ↓reduceIte, hval]
        have hrecomp : (m + 1) / 10 * 10 + (m + 1) % 10 = m + 1 := by omega
        rw [hrecomp]

theorem parseArrayToken_natToDecimalToken (n : Nat) :
    JsonPointer.parseArrayToken (natToDecimalToken n) = .ok (.index n) := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [natToDecimalToken, JsonPointer.parseArrayToken]
    obtain ⟨c, rest, hdigits, hspec⟩ := posDecimalDigitsAux_spec (m + 1) [] (Nat.succ_pos m)
    obtain ⟨hc1, hc9, hparse⟩ := hspec rfl
    rw [hdigits, String.toList_ofList]
    have hne_dash : c ≠ '-' := by
      intro h; subst h; exact absurd hc1 (by decide)
    have hne_zero_c : c ≠ '0' := by
      intro h; subst h; exact absurd hc1 (by decide)
    have hcond : ('1' ≤ c && c ≤ '9') = true := by
      simp [hc1, hc9]
    cases rest with
    | nil =>
      split
      · contradiction
      · rename_i h; injection h with h1; exact absurd h1 hne_dash
      · rename_i h; injection h with h1; exact absurd h1 hne_zero_c
      · rename_i h; injection h with h1; exact absurd h1 hne_zero_c
      · rename_i c' rest' h
        injection h with hc hrest
        subst hc; subst hrest
        simp only [hcond, ↓reduceIte, hparse]
        rfl
    | cons r rs =>
      split
      · simp at *
      · simp at *
      · simp at *
      · rename_i h; injection h with h1; exact absurd h1 hne_zero_c
      · rename_i c' rest' h
        injection h with hc hrest
        subst hc; subst hrest
        simp only [hcond, ↓reduceIte, hparse]
        rfl

/-! ## 5. Scalar-Unicode UTF-16 ↔ `String` key correspondence -/

private theorem char_toNat_ofNat_of_valid {n : Nat} (h : n.isValidChar) :
    (Char.ofNat n).toNat = n := by
  simp only [Char.ofNat, h, ↓reduceDIte]
  rfl

private theorem scalarUnicode_unitsToStringLossy_roundtrip (us : List UInt16) :
    JsonWire.scalarUnicode us = true →
    JsonWire.stringUnits (Jq.unitsToStringLossy us) = us := by
  have hmain : ∀ (n : Nat) (us : List UInt16), us.length = n →
      JsonWire.scalarUnicode us = true →
      JsonWire.stringUnits (Jq.unitsToStringLossy us) = us := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro us hlen hsc
      cases us with
      | nil => rfl
      | cons u rest =>
        rw [JsonWire.scalarUnicode.eq_def] at hsc
        dsimp only at hsc
        by_cases hhi : 0xD800 ≤ u.toNat ∧ u.toNat ≤ 0xDBFF
        · have hhiB : (decide (0xD800 ≤ u.toNat) && decide (u.toNat ≤ 0xDBFF)) = true := by
            simp [hhi.1, hhi.2]
          simp only [hhiB, ↓reduceIte] at hsc
          cases rest with
          | nil => simp at hsc
          | cons v tail =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hsc
            rcases hsc with ⟨⟨hlo1, hlo2⟩, htail⟩
            have hloB : (decide (0xDC00 ≤ v.toNat) && decide (v.toNat ≤ 0xDFFF)) = true := by
              simp [hlo1, hlo2]
            have hgo : Jq.unitsToStringLossy.go (u :: v :: tail) =
                Char.ofNat (0x10000 + (u.toNat - 0xD800) * 0x400 + v.toNat - 0xDC00) ::
                  Jq.unitsToStringLossy.go tail := by
              rw [Jq.unitsToStringLossy.go.eq_def]
              dsimp only
              simp only [hhiB, hloB, ↓reduceIte]
            have hvalid : (0x10000 + (u.toNat - 0xD800) * 0x400 + v.toNat - 0xDC00).isValidChar := by
              unfold Nat.isValidChar
              right; omega
            have hcharNat :
                (Char.ofNat (0x10000 + (u.toNat - 0xD800) * 0x400 + v.toNat - 0xDC00)).toNat =
                0x10000 + (u.toNat - 0xD800) * 0x400 + v.toNat - 0xDC00 :=
              char_toNat_ofNat_of_valid hvalid
            have hcu :
                JsonWire.charUnits (Char.ofNat (0x10000 + (u.toNat - 0xD800) * 0x400 + v.toNat - 0xDC00)) =
                [u, v] := by
              unfold JsonWire.charUnits
              rw [hcharNat]
              have hnotlt : ¬ (0x10000 + (u.toNat - 0xD800) * 0x400 + v.toNat - 0xDC00 < 0x10000) := by omega
              simp only [hnotlt, ↓reduceIte]
              have hu' : 0xD800 + (0x10000 + (u.toNat - 0xD800) * 0x400 + v.toNat - 0xDC00 - 0x10000) / 0x400 = u.toNat := by
                omega
              have hv' : 0xDC00 + (0x10000 + (u.toNat - 0xD800) * 0x400 + v.toNat - 0xDC00 - 0x10000) % 0x400 = v.toNat := by
                omega
              rw [hu', hv', UInt16.ofNat_toNat, UInt16.ofNat_toNat]
            have ihtail := ih tail.length (by simp at hlen; omega) tail rfl htail
            dsimp only [Jq.unitsToStringLossy, JsonWire.stringUnits] at ihtail ⊢
            rw [hgo, String.toList_ofList, List.flatMap_cons, hcu]
            simpa [String.toList_ofList] using ihtail
        · have hhiB : (decide (0xD800 ≤ u.toNat) && decide (u.toNat ≤ 0xDBFF)) = false := by
            rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
            omega
          simp only [hhiB, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            Bool.not_eq_true'] at hsc
          rcases hsc with ⟨hloB, hrest⟩
          have hnotlo : ¬ (0xDC00 ≤ u.toNat ∧ u.toNat ≤ 0xDFFF) := by
            intro h
            have : (decide (0xDC00 ≤ u.toNat) && decide (u.toNat ≤ 0xDFFF)) = true := by
              simp [h.1, h.2]
            rw [hloB] at this
            cases this
          have hgo : Jq.unitsToStringLossy.go (u :: rest) =
              Char.ofNat u.toNat :: Jq.unitsToStringLossy.go rest := by
            rw [Jq.unitsToStringLossy.go.eq_def]
            dsimp only
            simp only [hhiB, hloB, Bool.false_eq_true, ↓reduceIte]
          have huLt : u.toNat < 0x10000 := u.toNat_lt
          have hvalid : u.toNat.isValidChar := by
            unfold Nat.isValidChar
            by_cases hlt : u.toNat < 0xD800
            · exact Or.inl hlt
            · exact Or.inr ⟨by omega, by omega⟩
          have hcharNat : (Char.ofNat u.toNat).toNat = u.toNat :=
            char_toNat_ofNat_of_valid hvalid
          have hcu : JsonWire.charUnits (Char.ofNat u.toNat) = [u] := by
            unfold JsonWire.charUnits
            rw [hcharNat]
            simp [huLt]
          have ihrest := ih rest.length (by simp at hlen; omega) rest rfl hrest
          dsimp only [Jq.unitsToStringLossy, JsonWire.stringUnits] at ihrest ⊢
          rw [hgo, String.toList_ofList, List.flatMap_cons, hcu]
          simpa [String.toList_ofList] using ihrest
  exact hmain us.length us rfl

theorem unitsToStringLossy_eq_iff_of_scalarUnicode {k : JsonWire.Units} {s : String}
    (hsc : JsonWire.scalarUnicode k = true) :
    (Jq.unitsToStringLossy k == s) = (k == JsonWire.stringUnits s) := by
  by_cases h : Jq.unitsToStringLossy k = s
  · have hk : k = JsonWire.stringUnits s := by
      rw [← h]
      exact (scalarUnicode_unitsToStringLossy_roundtrip k hsc).symm
    simp [hk, unitsToStringLossy_stringUnits]
  · have hk : k ≠ JsonWire.stringUnits s := by
      intro heq
      apply h
      rw [heq]
      exact unitsToStringLossy_stringUnits s
    simp [h, hk]

/-! ## 6. `lookupMembers` unique ↔ `lookupAssoc` -/

private theorem foldl_lookupAssoc_none_of_filter_nil {V : Type}
    (ms : List (String × V)) (k : String)
    (h : ms.filter (fun p => p.1 == k) = []) (init : Option V) :
    ms.foldl (fun acc (k', v) => if k' == k then some v else acc) init = init := by
  induction ms generalizing init with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k', v⟩
    by_cases hk : (k' == k) = true
    · simp only [List.filter_cons, hk, ↓reduceIte] at h
      cases h
    · have hkF : (k' == k) = false := Bool.eq_false_iff.mpr hk
      simp only [List.filter_cons, hkF, Bool.false_eq_true, ↓reduceIte] at h
      simp only [List.foldl_cons, hkF, Bool.false_eq_true, ↓reduceIte]
      exact ih h init

theorem lookupMembers_unique_imp_lookupAssoc {V : Type}
    {ms : List (String × V)} {k : String} {v : V}
    (h : JsonPointer.lookupMembers ms k = .unique v) :
    Jq.lookupAssoc ms k = some v := by
  unfold JsonPointer.lookupMembers at h
  have hfilt : ∃ k', ms.filter (fun p => p.1 == k) = [(k', v)] := by
    cases hf : ms.filter (fun p => p.1 == k) with
    | nil => simp [hf] at h
    | cons p ps =>
      cases ps with
      | nil =>
        simp [hf] at h
        exact ⟨p.1, by cases h; rfl⟩
      | cons q qs => simp [hf] at h
  rcases hfilt with ⟨k', hfilt⟩
  have hgen : ∀ (xs : List (String × V)) (init : Option V),
      xs.filter (fun p => p.1 == k) = [(k', v)] →
      xs.foldl (fun acc (k'', v'') => if k'' == k then some v'' else acc) init = some v := by
    intro xs
    induction xs with
    | nil => intro _ hf; simp at hf
    | cons p ps ih =>
      intro init hf
      rcases p with ⟨k'', v''⟩
      by_cases hk : (k'' == k) = true
      · simp only [List.filter_cons, hk, ↓reduceIte, List.cons.injEq, Prod.mk.injEq] at hf
        rcases hf with ⟨⟨_, hv⟩, hnil⟩
        subst hv
        simp only [List.foldl_cons, hk, ↓reduceIte]
        exact foldl_lookupAssoc_none_of_filter_nil ps k hnil (some v'')
      · have hkF : (k'' == k) = false := Bool.eq_false_iff.mpr hk
        simp only [List.filter_cons, hkF, Bool.false_eq_true, ↓reduceIte] at hf
        simp only [List.foldl_cons, hkF, Bool.false_eq_true, ↓reduceIte]
        exact ih init hf
  exact hgen ms none hfilt

/-! ## 7. RFC 6901 ↔ `jq` on aligned carriers -/

theorem jq_of_pointer_key_unique {V : Type} [JsonPointer.JsonPointerView V] [Jq.JsonCarrier V]
    [AlignedCarrier V] {v child : V} {ms : List (String × V)} {k : String}
    (hview : JsonPointer.JsonPointerView.view v = .object ms)
    (huniq : JsonPointer.lookupMembers ms k = .unique child)
    (step : Nat) (env : Jq.Env V) :
    JsonPointer.resolveStep step v k = .ok child ∧
    Jq.eval env (.field .identity k false) v = Jq.Outcome.pure child := by
  have hjqView : Jq.JsonCarrier.view v = .object ms :=
    (AlignedCarrier.view_object_iff v ms).mp hview
  constructor
  · simp [JsonPointer.resolveStep, hview, huniq]
  · simp [Jq.eval_field_eq, Jq.eval_identity, Jq.Outcome.bind_pure_left,
      Jq.indexField, hjqView, lookupMembers_unique_imp_lookupAssoc huniq]

theorem jq_of_pointer_index_inBounds {V : Type} [JsonPointer.JsonPointerView V] [Jq.JsonCarrier V]
    [AlignedCarrier V] {v : V} {xs : Array V} {i : Nat}
    (hview : JsonPointer.JsonPointerView.view v = .array xs)
    (hlt : i < xs.size)
    (hnum : Jq.JsonCarrier.view (Jq.JsonCarrier.mkNumber (V := V) (.ofNat i)) =
      .number (.ofNat i))
    (step : Nat) (env : Jq.Env V) :
    JsonPointer.resolveStep step v (natToDecimalToken i) = .ok xs[i] ∧
    Jq.eval env (.index .identity (.lit (.number (.ofNat i))) false) v =
      Jq.Outcome.pure xs[i] := by
  have hjqView : Jq.JsonCarrier.view v = .array xs.toList :=
    (AlignedCarrier.view_array_iff v xs).mp hview
  constructor
  · simp [JsonPointer.resolveStep, hview, parseArrayToken_natToDecimalToken, hlt]
  · have htrunc : Jq.Num.truncInt (.ofNat i) = Int.ofNat i := by
      simp [Jq.Num.truncInt, Jq.Num.ofNat, Jq.Num.scalePow10]
    have hnotneg : ¬ (Int.ofNat i < 0) := Int.not_lt.mpr (Int.natCast_nonneg i)
    have htoNat : (Int.ofNat i).toNat = i := rfl
    have hget : xs.toList[i]? = some xs[i] := by
      rw [List.getElem?_eq_getElem (by simpa using hlt)]
      rfl
    change (Jq.eval env .identity v).bind (fun t =>
      (Jq.eval env (.lit (.number (.ofNat i))) v).bind (fun idxVal =>
        Jq.indexByValue t idxVal false)) = Jq.Outcome.pure xs[i]
    rw [Jq.eval_identity, Jq.Outcome.bind_pure_left, Jq.eval_lit, Jq.Outcome.bind_pure_left]
    simp only [Jq.evalLiteral, Jq.indexByValue, hjqView, hnum, Jq.indexInt, htrunc, hnotneg,
      ↓reduceIte, htoNat, hget]

/-! ## 8. Three-way `JsonWire.Path` / `JsonPathProfile` ↔ RFC 6901 ↔ `jq` on `JsonWire.Ast` -/

private theorem wire_num_ofInt_view (z : Int) :
    Jq.JsonCarrier.view (Jq.JsonCarrier.mkNumber (V := JsonWire.Ast JsonWire.Decimal) (.ofInt z)) =
      .number (.ofInt z) := by
  simp only [Jq.JsonCarrier.view, Jq.JsonCarrier.mkNumber, jqNumToWireDecimal, wireDecimalToJqNum,
    wireDecimalToJson_jsonDecimalToWire, Jq.Num.ofDecimal, Jq.Num.toDecimal, Jq.Num.ofInt]
  congr 1
  by_cases hz : z < 0
  · simp [hz]; omega
  · simp [hz]; omega

private theorem filter_entries_scalarUnicode {N : Type} :
    (entries : JsonWire.Syn N .obj) → (name : String) →
    AllKeysScalarUnicode entries →
    (entries.toEntries.map fun (k, v) => (Jq.unitsToStringLossy k, v)).filter (fun p => p.1 == name) =
      (entries.toEntries.filter (fun e => e.1 == JsonWire.stringUnits name)).map
        (fun (k, v) => (Jq.unitsToStringLossy k, v))
  | .objNil, _, _ => by simp
  | .objCons k v rest, name, hsc => by
    rcases hsc with ⟨hk, _, hrest⟩
    simp only [RawSyn.toEntries, List.map_cons, List.filter_cons]
    rw [unitsToStringLossy_eq_iff_of_scalarUnicode hk]
    cases (k == JsonWire.stringUnits name) <;> simp [filter_entries_scalarUnicode rest name hrest]

private theorem allKeysScalarUnicode_of_mem_toList {N : Type} :
    {xs : JsonWire.Syn N .arr} → {i : Nat} → {child : JsonWire.Ast N} →
    AllKeysScalarUnicode xs → xs.toList[i]? = some child →
    AllKeysScalarUnicode child
  | .nil, _, _, _, hget => by simp at hget
  | .cons x _, 0, _, hsc, hget => by
    rcases hsc with ⟨hx, _⟩
    simp at hget
    subst hget
    exact hx
  | .cons _ rest, i + 1, _, hsc, hget => by
    rcases hsc with ⟨_, hrest⟩
    simp at hget
    exact allKeysScalarUnicode_of_mem_toList hrest hget

private theorem allKeysScalarUnicode_of_filter_entry {N : Type} :
    {entries : JsonWire.Syn N .obj} → {p : JsonWire.Units × JsonWire.Ast N} →
    {pred : JsonWire.Units × JsonWire.Ast N → Bool} →
    AllKeysScalarUnicode entries →
    p ∈ entries.toEntries.filter pred →
    AllKeysScalarUnicode p.2
  | .objNil, _, _, _, hmem => by simp at hmem
  | .objCons k v rest, p, pred, hsc, hmem => by
    rcases hsc with ⟨_, hv, hrest⟩
    simp only [RawSyn.toEntries, List.filter_cons] at hmem
    by_cases hp : pred (k, v) = true
    · simp only [hp, ↓reduceIte, List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · exact hv
      · exact allKeysScalarUnicode_of_filter_entry hrest htail
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hmem
      exact allKeysScalarUnicode_of_filter_entry hrest hmem

theorem stepReaches_implies_pointer_and_jq
    {root child : JsonWire.Ast JsonWire.Decimal} {step : JsonStep}
    (hsc : AllKeysScalarUnicode root)
    (hreach : JsonWire.Path.StepReaches root step child)
    (idxStep : Nat) (env : Jq.Env (JsonWire.Ast JsonWire.Decimal)) :
    AllKeysScalarUnicode child ∧
    JsonPointer.resolveStep idxStep root (jsonStepToPointerToken step) = .ok child ∧
    Jq.eval env (jsonStepToJqExpr .identity step) root = Jq.Outcome.pure child := by
  cases hreach with
  | index hget =>
    rename_i items i
    have hchildSc : AllKeysScalarUnicode child :=
      allKeysScalarUnicode_of_mem_toList hsc hget
    have hlt : i < items.toList.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hget
      cases hget
    have hval : items.toList.toArray[i]'(by simpa using hlt) = child := by
      have := List.getElem?_eq_getElem hlt
      rw [hget] at this
      exact Option.some.inj this.symm
    have hnum : Jq.JsonCarrier.view
        (Jq.JsonCarrier.mkNumber (V := JsonWire.Ast JsonWire.Decimal) (.ofNat i)) =
        .number (.ofNat i) := wire_num_ofInt_view (Int.ofNat i)
    have hboth := jq_of_pointer_index_inBounds (V := JsonWire.Ast JsonWire.Decimal)
      (v := .list items) (xs := items.toList.toArray) (i := i) rfl (by simpa using hlt) hnum
      idxStep env
    rw [hval] at hboth
    exact ⟨hchildSc, hboth.1, hboth.2⟩
  | key hfilt =>
    rename_i entries name units
    have hmem : (units, child) ∈ entries.toEntries.filter (fun e => e.1 == JsonWire.stringUnits name) := by
      rw [hfilt]; exact List.mem_singleton_self _
    have hchildSc : AllKeysScalarUnicode child :=
      allKeysScalarUnicode_of_filter_entry hsc hmem
    have hlookup :
        JsonPointer.lookupMembers
          (entries.toEntries.map fun (k, v) => (Jq.unitsToStringLossy k, v)) name =
        .unique child := by
      unfold JsonPointer.lookupMembers
      rw [filter_entries_scalarUnicode entries name hsc, hfilt]
      rfl
    have hboth := jq_of_pointer_key_unique (V := JsonWire.Ast JsonWire.Decimal)
      (v := .map entries)
      (ms := entries.toEntries.map fun (k, v) => (Jq.unitsToStringLossy k, v))
      (k := name) rfl hlookup idxStep env
    exact ⟨hchildSc, hboth.1, hboth.2⟩

theorem readStep_resolve_implies_jq
    {root child : JsonWire.Ast JsonWire.Decimal} {rstep : JsonPathProfile.ReadStep}
    (hsc : AllKeysScalarUnicode root)
    (hres : JsonPathProfile.resolveStep root rstep = .ok (some child))
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal)) :
    AllKeysScalarUnicode child ∧
    Jq.eval env (readStepToJqExpr .identity rstep) root = Jq.Outcome.pure child := by
  cases rstep with
  | absolute step =>
    have hreach : JsonWire.Path.StepReaches root step child := by
      have hstep : RawJsonPath.resolveStepBy JsonWire.stringUnits
          JsonWire.Path.LookupError.duplicateKey root step = .ok (some child) := by
        simpa [JsonPathProfile.resolveStep, JsonWire.Path.resolveStep] using hres
      have h1 : JsonWire.Path.resolve root [step] = .ok (some child) := by
        simp [JsonWire.Path.resolve, RawJsonPath.resolveBy, hstep]
      have hreaches := JsonWire.Path.resolve_eq_ok_some_iff.mp h1
      cases hreaches with
      | cons edge tail =>
        cases tail
        exact edge
    obtain ⟨hchildSc, _, hjq⟩ := stepReaches_implies_pointer_and_jq hsc hreach 0 env
    exact ⟨hchildSc, hjq⟩
  | fromEnd d =>
    cases root with
    | scalar _ => simp [JsonPathProfile.resolveStep] at hres
    | map _ => simp [JsonPathProfile.resolveStep] at hres
    | list elems =>
      simp only [JsonPathProfile.resolveStep] at hres
      split at hres
      · rename_i hle
        have hget : elems.toList[elems.toList.length - d.val]? = some child :=
          Except.ok.inj hres
        have hchildSc : AllKeysScalarUnicode child :=
          allKeysScalarUnicode_of_mem_toList hsc hget
        have hnum := wire_num_ofInt_view (-Int.ofNat d.val)
        have htrunc : Jq.Num.truncInt (.ofInt (-Int.ofNat d.val)) = -Int.ofNat d.val := by
          simp [Jq.Num.truncInt, Jq.Num.ofInt, Jq.Num.scalePow10]
        have hneg : (-Int.ofNat d.val) < 0 := by
          rw [Int.ofNat_eq_natCast]; have := d.property; omega
        have hnormNonneg : ¬ (Int.ofNat elems.toList.length + -Int.ofNat d.val < 0) := by
          rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
        have htoNat : (Int.ofNat elems.toList.length + -Int.ofNat d.val).toNat =
            elems.toList.length - d.val := by
          rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
        refine ⟨hchildSc, ?_⟩
        change (Jq.eval env .identity (.list elems)).bind (fun t =>
          (Jq.eval env (.lit (.number (.ofInt (-Int.ofNat d.val)))) (.list elems)).bind (fun idxVal =>
            Jq.indexByValue t idxVal false)) = Jq.Outcome.pure child
        rw [Jq.eval_identity, Jq.Outcome.bind_pure_left, Jq.eval_lit, Jq.Outcome.bind_pure_left]
        simp only [Jq.evalLiteral, Jq.indexByValue, hnum]
        simp only [Jq.JsonCarrier.view, Jq.indexInt, htrunc, hneg, ↓reduceIte, hnormNonneg,
          htoNat, hget]
      · simp at hres

private theorem eval_jsonStepToJqExpr_bind {V : Type} [Jq.JsonCarrier V]
    (env : Jq.Env V) (base : Jq.Expr) (step : JsonStep) (v : V) :
    Jq.eval env (jsonStepToJqExpr base step) v =
      (Jq.eval env base v).bind (fun u => Jq.eval env (jsonStepToJqExpr .identity step) u) := by
  cases step with
  | key k =>
    simp [jsonStepToJqExpr, Jq.eval_field_eq, Jq.eval_identity, Jq.Outcome.bind_pure_left]
  | index i =>
    change (Jq.eval env base v).bind (fun t =>
      (Jq.eval env (.lit (.number (.ofNat i))) v).bind (fun idxVal =>
        Jq.indexByValue t idxVal false)) =
      (Jq.eval env base v).bind (fun u =>
        (Jq.eval env .identity u).bind (fun t =>
          (Jq.eval env (.lit (.number (.ofNat i))) u).bind (fun idxVal =>
            Jq.indexByValue t idxVal false)))
    congr 1
    funext u
    simp [Jq.eval_identity, Jq.eval_lit, Jq.Outcome.bind_pure_left]

private theorem eval_readStepToJqExpr_bind {V : Type} [Jq.JsonCarrier V]
    (env : Jq.Env V) (base : Jq.Expr) (rstep : JsonPathProfile.ReadStep) (v : V) :
    Jq.eval env (readStepToJqExpr base rstep) v =
      (Jq.eval env base v).bind (fun u => Jq.eval env (readStepToJqExpr .identity rstep) u) := by
  cases rstep with
  | absolute step => exact eval_jsonStepToJqExpr_bind env base step v
  | fromEnd d =>
    change (Jq.eval env base v).bind (fun t =>
      (Jq.eval env (.lit (.number (.ofInt (-Int.ofNat d.val)))) v).bind (fun idxVal =>
        Jq.indexByValue t idxVal false)) =
      (Jq.eval env base v).bind (fun u =>
        (Jq.eval env .identity u).bind (fun t =>
          (Jq.eval env (.lit (.number (.ofInt (-Int.ofNat d.val)))) u).bind (fun idxVal =>
            Jq.indexByValue t idxVal false)))
    congr 1
    funext u
    simp [Jq.eval_identity, Jq.eval_lit, Jq.Outcome.bind_pure_left]

private theorem eval_foldl_jsonStep {V : Type} [Jq.JsonCarrier V]
    (env : Jq.Env V) (path : JsonPath) (base : Jq.Expr) (v : V) :
    Jq.eval env (path.foldl jsonStepToJqExpr base) v =
      (Jq.eval env base v).bind (fun u => Jq.eval env (jsonPathToJqExpr path) u) := by
  induction path generalizing base v with
  | nil =>
    simp [jsonPathToJqExpr, Jq.eval_identity, Jq.Outcome.bind_pure_right]
  | cons step rest ih =>
    simp only [List.foldl_cons]
    rw [ih (jsonStepToJqExpr base step) v, eval_jsonStepToJqExpr_bind, Jq.Outcome.bind_assoc]
    congr 1
    funext u
    unfold jsonPathToJqExpr
    simp only [List.foldl_cons]
    exact (ih (jsonStepToJqExpr .identity step) u).symm

private theorem eval_foldl_readStep {V : Type} [Jq.JsonCarrier V]
    (env : Jq.Env V) (path : JsonPathProfile.ReadPath) (base : Jq.Expr) (v : V) :
    Jq.eval env (path.foldl readStepToJqExpr base) v =
      (Jq.eval env base v).bind (fun u => Jq.eval env (readPathToJqExpr path) u) := by
  induction path generalizing base v with
  | nil =>
    simp [readPathToJqExpr, Jq.eval_identity, Jq.Outcome.bind_pure_right]
  | cons rstep rest ih =>
    simp only [List.foldl_cons]
    rw [ih (readStepToJqExpr base rstep) v, eval_readStepToJqExpr_bind, Jq.Outcome.bind_assoc]
    congr 1
    funext u
    unfold readPathToJqExpr
    simp only [List.foldl_cons]
    exact (ih (readStepToJqExpr .identity rstep) u).symm

theorem three_way_of_wirePath_reaches
    {root target : JsonWire.Ast JsonWire.Decimal} {path : JsonPath}
    (hsc : AllKeysScalarUnicode root)
    (hreach : JsonWire.Path.Reaches root path target)
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal)) :
    JsonWire.Path.resolve root path = .ok (some target) ∧
    JsonPointer.resolve root (jsonPathToPointer path) = .ok target ∧
    Jq.eval env (jsonPathToJqExpr path) root = Jq.Outcome.pure target := by
  have haux : ∀ (idx : Nat) {r t : JsonWire.Ast JsonWire.Decimal} {p : JsonPath},
      AllKeysScalarUnicode r →
      JsonWire.Path.Reaches r p t →
      JsonPointer.resolveAux idx r (p.map jsonStepToPointerToken) = .ok t ∧
      Jq.eval env (jsonPathToJqExpr p) r = Jq.Outcome.pure t := by
    intro idx r t p hr hre
    induction hre generalizing idx with
    | nil _ =>
      exact ⟨rfl, rfl⟩
    | cons edge tail ih =>
      rename_i r0 child t0 step rest
      obtain ⟨hchildSc, hptrStep, hjqStep⟩ := stepReaches_implies_pointer_and_jq hr edge idx env
      obtain ⟨hptrTail, hjqTail⟩ := ih (idx + 1) hchildSc
      constructor
      · simp only [List.map_cons, JsonPointer.resolveAux, bind, Except.bind, hptrStep]
        exact hptrTail
      · unfold jsonPathToJqExpr
        simp only [List.foldl_cons]
        rw [eval_foldl_jsonStep, hjqStep, Jq.Outcome.bind_pure_left]
        exact hjqTail
  obtain ⟨hptr, hjq⟩ := haux 0 hsc hreach
  exact ⟨JsonWire.Path.resolve_eq_ok_some_iff.mpr hreach, hptr, hjq⟩

theorem jq_eval_of_readPath_resolve_some
    {root target : JsonWire.Ast JsonWire.Decimal} {rpath : JsonPathProfile.ReadPath}
    (hsc : AllKeysScalarUnicode root)
    (hres : JsonPathProfile.resolve root rpath = .ok (some target))
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal)) :
    Jq.eval env (readPathToJqExpr rpath) root = Jq.Outcome.pure target := by
  induction rpath generalizing root with
  | nil =>
    simp [JsonPathProfile.resolve] at hres
    subst hres
    rfl
  | cons rstep rest ih =>
    simp only [JsonPathProfile.resolve] at hres
    cases hstep : JsonPathProfile.resolveStep root rstep with
    | error e => simp [hstep] at hres
    | ok opt =>
      cases opt with
      | none => simp [hstep] at hres
      | some child =>
        simp only [hstep] at hres
        obtain ⟨hchildSc, hjqStep⟩ := readStep_resolve_implies_jq hsc hstep env
        unfold readPathToJqExpr
        simp only [List.foldl_cons]
        rw [eval_foldl_readStep, hjqStep, Jq.Outcome.bind_pure_left]
        exact ih hchildSc hres

/-! ## 8b. Typed `Jq.JqPath` / `Jq.getPath` correspondence -/

private theorem jq_getPath_step_of_stepReaches
    {root child : JsonWire.Ast JsonWire.Decimal} {step : JsonStep}
    (hsc : AllKeysScalarUnicode root)
    (hreach : JsonWire.Path.StepReaches root step child)
    (rest : Jq.JqPath) :
    Jq.getPath root (jsonStepToJqPathSeg step :: rest) = Jq.getPath child rest := by
  cases hreach with
  | index hget =>
    rename_i items i
    have hnotneg : ¬ (Int.ofNat i < 0) := Int.not_lt.mpr (Int.natCast_nonneg i)
    have htoNat : (Int.ofNat i).toNat = i := rfl
    simp only [jsonStepToJqPathSeg, Jq.getPath, Jq.JsonCarrier.view, Jq.indexInt,
      hnotneg, ↓reduceIte, htoNat, hget]
  | key hfilt =>
    rename_i entries name units
    have hlookup :
        JsonPointer.lookupMembers
          (entries.toEntries.map fun (k, v) => (Jq.unitsToStringLossy k, v)) name =
        .unique child := by
      unfold JsonPointer.lookupMembers
      rw [filter_entries_scalarUnicode entries name hsc, hfilt]
      rfl
    simp only [jsonStepToJqPathSeg, Jq.getPath, Jq.indexField, Jq.JsonCarrier.view,
      lookupMembers_unique_imp_lookupAssoc hlookup, Jq.Outcome.bind_pure_left]

theorem jq_getPath_of_wirePath_reaches
    {root target : JsonWire.Ast JsonWire.Decimal} {path : JsonPath}
    (hsc : AllKeysScalarUnicode root)
    (hreach : JsonWire.Path.Reaches root path target) :
    Jq.getPath root (jsonPathToJqPath path) = Jq.Outcome.pure target := by
  induction hreach with
  | nil _ => rfl
  | cons edge _ ih =>
    rename_i r0 child t0 step rest
    have hchildSc := (stepReaches_implies_pointer_and_jq hsc edge 0 Jq.Env.empty).1
    simp only [jsonPathToJqPath, List.map_cons]
    rw [jq_getPath_step_of_stepReaches hsc edge]
    exact ih hchildSc

private theorem jq_getPath_readStep_of_resolve_some
    {root child : JsonWire.Ast JsonWire.Decimal} {rstep : JsonPathProfile.ReadStep}
    (hsc : AllKeysScalarUnicode root)
    (hres : JsonPathProfile.resolveStep root rstep = .ok (some child))
    (rest : Jq.JqPath) :
    Jq.getPath root (readStepToJqPathSeg rstep :: rest) = Jq.getPath child rest := by
  cases rstep with
  | absolute step =>
    have hstep : RawJsonPath.resolveStepBy JsonWire.stringUnits
        JsonWire.Path.LookupError.duplicateKey root step = .ok (some child) := by
      simpa [JsonPathProfile.resolveStep, JsonWire.Path.resolveStep] using hres
    have h1 : JsonWire.Path.resolve root [step] = .ok (some child) := by
      simp [JsonWire.Path.resolve, RawJsonPath.resolveBy, hstep]
    have hreaches := JsonWire.Path.resolve_eq_ok_some_iff.mp h1
    cases hreaches with
    | cons edge tail =>
      cases tail
      exact jq_getPath_step_of_stepReaches hsc edge rest
  | fromEnd d =>
    cases root with
    | scalar _ => simp [JsonPathProfile.resolveStep] at hres
    | map _ => simp [JsonPathProfile.resolveStep] at hres
    | list elems =>
      simp only [JsonPathProfile.resolveStep] at hres
      split at hres
      · rename_i hle
        have hget : elems.toList[elems.toList.length - d.val]? = some child :=
          Except.ok.inj hres
        have hneg : (-Int.ofNat d.val) < 0 := by
          rw [Int.ofNat_eq_natCast]; have := d.property; omega
        have hnormNonneg : ¬ (Int.ofNat elems.toList.length + -Int.ofNat d.val < 0) := by
          rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
        have htoNat : (Int.ofNat elems.toList.length + -Int.ofNat d.val).toNat =
            elems.toList.length - d.val := by
          rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
        simp only [readStepToJqPathSeg, Jq.getPath, Jq.JsonCarrier.view, Jq.indexInt,
          hneg, ↓reduceIte, hnormNonneg, htoNat, hget]
      · simp at hres

theorem jq_getPath_of_readPath_resolve_some
    {root target : JsonWire.Ast JsonWire.Decimal} {rpath : JsonPathProfile.ReadPath}
    (hsc : AllKeysScalarUnicode root)
    (hres : JsonPathProfile.resolve root rpath = .ok (some target)) :
    Jq.getPath root (readPathToJqPath rpath) = Jq.Outcome.pure target := by
  induction rpath generalizing root with
  | nil =>
    simp [JsonPathProfile.resolve] at hres
    subst hres
    rfl
  | cons rstep rest ih =>
    simp only [JsonPathProfile.resolve] at hres
    cases hstep : JsonPathProfile.resolveStep root rstep with
    | error e => simp [hstep] at hres
    | ok opt =>
      cases opt with
      | none => simp [hstep] at hres
      | some child =>
        simp only [hstep] at hres
        have hchildSc := (readStep_resolve_implies_jq hsc hstep Jq.Env.empty).1
        simp only [readPathToJqPath, List.map_cons]
        rw [jq_getPath_readStep_of_resolve_some hsc hstep]
        exact ih hchildSc hres

/-! ## 9. Encode / decode / query correspondence on RFC 8259 bytes -/

theorem parseWireBytes_encode (a : JsonWire.Ast JsonWire.Decimal) :
    parseWireBytes (JsonWire.encode a) = .ok a := by
  simp [parseWireBytes, JsonWire.parse_encode]

theorem queryPointerOnWireBytes_encode (a : JsonWire.Ast JsonWire.Decimal)
    (ptr : JsonPointer.JsonPointer) :
    queryPointerOnWireBytes (JsonWire.encode a) ptr =
      (queryPointer a ptr).mapError PointerEvalError.resolve := by
  simp [queryPointerOnWireBytes, parseWireBytes_encode, bind, Except.bind, Except.mapError]

theorem queryPointerStrOnWireBytes_encode (a : JsonWire.Ast JsonWire.Decimal) (ptrStr : String) :
    queryPointerStrOnWireBytes (JsonWire.encode a) ptrStr = queryPointerStr a ptrStr := by
  simp [queryPointerStrOnWireBytes, parseWireBytes_encode, bind, Except.bind, Except.mapError]

theorem queryJqOnWireBytes_encode (filterSrc : String) (a : JsonWire.Ast JsonWire.Decimal)
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal)) :
    queryJqOnWireBytes filterSrc (JsonWire.encode a) env =
      (queryJqStr filterSrc a env).mapError JqStageError.query := by
  simp only [queryJqOnWireBytes, queryJqStr, Jq.run, parseWireBytes_encode, bind, Except.bind,
    Except.mapError]
  cases Jq.compile filterSrc <;> rfl

theorem queryRfc9535SingularOnWireBytes_encode (a : JsonWire.Ast JsonWire.Decimal)
    (q : JsonPathProfile.Rfc9535.Query) :
    queryRfc9535SingularOnWireBytes (JsonWire.encode a) q =
      match JsonPathProfile.Rfc9535.lower q with
      | .error e => .error (.rfc9535Admission e)
      | .ok path => (JsonPathProfile.resolve a path).mapError SingularPathError.lookup := by
  simp only [queryRfc9535SingularOnWireBytes, parseWireBytes_encode, bind, Except.bind,
    Except.mapError]
  cases JsonPathProfile.Rfc9535.lower q <;> rfl

theorem querySqliteSingularOnWireBytes_encode (a : JsonWire.Ast JsonWire.Decimal)
    (p : JsonPathProfile.SQLite.Path) :
    querySqliteSingularOnWireBytes (JsonWire.encode a) p =
      match JsonPathProfile.SQLite.lowerRead p with
      | .error e => .error (.sqliteAdmission e)
      | .ok path => (JsonPathProfile.resolve a path).mapError SingularPathError.lookup := by
  simp only [querySqliteSingularOnWireBytes, parseWireBytes_encode, bind, Except.bind,
    Except.mapError]
  cases JsonPathProfile.SQLite.lowerRead p <;> rfl

end Silmaril.Proofs.Formats.JsonQuery
