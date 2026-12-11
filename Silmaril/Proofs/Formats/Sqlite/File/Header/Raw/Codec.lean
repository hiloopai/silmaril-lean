module

public import Silmaril.Formats.Sqlite.File.Header.Raw.Defs
import Silmaril.Formats.Sqlite.File.Header.Frame.Thms
import Silmaril.Prelude.Sector.Digits.Thms

public section
open Silmaril.Formats Silmaril.Formats.Sqlite.File Silmaril.Formats.Sqlite.File.Header
open Silmaril.Formats.Sqlite.File.Header.Raw
namespace Silmaril.Proofs.Formats.Sqlite.File.Header.Raw

universe u

theorem decode?_iff (b : ByteArray) (h : Raw) :
    decode? b = some h ↔ b = h.encode := by
  rcases h with ⟨⟨bs⟩, hs⟩
  change bs.size = 100 at hs
  simp [decode?, encode]
  grind

theorem toNat_lt (h : Raw) : h.toNat < 256^100 := by
  simpa [toNat, h.size] using Base256.leVal_lt h.bytes.toList.reverse

theorem ofNat?_iff (n : Nat) (h : Raw) :
    ofNat? n = some h ↔ n = h.toNat := by
  constructor
  · unfold ofNat?
    split
    · rename_i fits
      intro e
      have eq := (decode?_iff _ _).mp e
      change n = KBytes.leVal h.encode.data.toList.reverse
      rw [← eq, List.toList_data_toByteArray, List.reverse_reverse,
        KBytes.leVal_unpack, Nat.mod_eq_of_lt fits]
    · simp
  · rintro rfl
    rw [ofNat?, ite_eq_left (toNat_lt h), decode?_iff]
    have inv := KBytes.unpack_leVal h.bytes.toList.reverse
    rw [List.length_reverse, Bytes.length_toList, h.size] at inv
    rw [toNat, inv, List.reverse_reverse]
    exact congrArg Bytes.data (Bytes.ofList_toList h.bytes)

theorem ofNat?_isSome (n : Nat) : (ofNat? n).isSome ↔ n < 256^100 := by
  have len := Bytes.length_ofList (KBytes.unpack 100 n).reverse
  rw [List.length_reverse, KBytes.length_unpack] at len
  simp only [Bytes.length, Bytes.ofList] at len
  by_cases hn : n < 256^100 <;> simp only [ofNat?, hn, ↓reduceIte, decode?, len, ↓reduceDIte] <;> simp

private theorem mapM_some (f : Nat → Option UInt8) (is : List Nat) (bs : List UInt8) :
    is.mapM f = some bs ↔ is.map f = bs.map some := by
  induction is generalizing bs with
  | nil => cases bs <;> simp
  | cons i is ih =>
    cases bs <;> cases e : f i <;> simp [List.mapM_cons, e, ← ih] <;> cases is.mapM f <;> simp

private theorem prefix_iff (f : Nat → Option UInt8) (h : Raw) :
    (List.range 100).mapM f = some h.bytes.toList ↔
      ∀ i, i < 100 → f i = h.encode[i]? := by
  rw [mapM_some]
  have len : h.bytes.toList.length = 100 := by simp [h.size]
  have byte (i : Nat) : h.bytes.toList[i]? = h.encode[i]? := by
    simp [Bytes.toList, encode]; rfl
  constructor
  · intro e i hi
    have := congrArg (fun xs : List (Option UInt8) => xs[i]?) e
    simpa [← byte, hi, len] using this
  · intro e
    apply List.ext_getElem
    · simp [len]
    · intro i hi _
      have lt : i < 100 := by simpa using hi
      simpa [← byte, lt, len] using e i lt

theorem read?_iff {V : Type u} [View.Ops V] (v : V) (h : Raw) :
    Raw.read? v = some h ↔ Observed v h := by
  unfold Raw.read? Observed
  by_cases short : View.extent v < 100
  · simp [short, Nat.not_le.mpr short]
  simp only [short, ↓reduceIte, Nat.le_of_not_gt short, true_and, ← prefix_iff]
  cases (List.range 100).mapM (View.byte? v) with
  | none => simp
  | some bs =>
    simp only [Option.bind_eq_bind, Option.bind_some, decode?_iff, Option.some.injEq]
    constructor
    · intro e
      simpa [Bytes.toList, encode] using congrArg (fun b : ByteArray => b.data.toList) e
    · rintro rfl
      exact congrArg Bytes.data (Bytes.ofList_toList h.bytes)

theorem read?_encode (h : Raw) : Raw.read? (View.ofByteArray h.encode) = some h := by
  apply (read?_iff _ _).mpr
  refine ⟨(Nat.le_of_eq h.size.symm), fun i hi => ?_⟩
  change (View.ofBytes h.bytes).get? i = _
  simp [View.get?, View.ofBytes, h.size, hi, encode]

theorem project?_of_read? (b : Bytes) (h : Raw) (e : Raw.read? (View.ofBytes b) = some h) :
    h.project? = parseHeader? b := by
  obtain ⟨len, same⟩ := (read?_iff _ _).mp e
  apply parseHeader?_frame _ _ (Nat.le_of_eq h.size.symm) len
  intro i hi
  have eq := same i hi
  change (View.ofBytes b).get? i = _ at eq
  rw [eq]
  simp [View.get?, View.ofBytes, h.size, hi, encode]

end Silmaril.Proofs.Formats.Sqlite.File.Header.Raw
