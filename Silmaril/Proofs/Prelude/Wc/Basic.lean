module

public import Silmaril.Prelude.Wc.Defs
public import Silmaril.Prelude.KWBytes.Thms
import Init.Omega

@[expose] public section

namespace Silmaril.Proofs.Prelude.Wc

open Silmaril.Wc

private theorem blank_nat : ∀ n, n < 256 → blank n.toUInt8 = ByteText.isSpace n.toUInt8 := by
  decide +kernel

theorem blank_eq_isSpace (b : UInt8) : blank b = ByteText.isSpace b := by
  have := blank_nat b.toNat b.toNat_lt
  rwa [show b.toNat.toUInt8 = b from UInt8.ofNat_toNat] at this

private theorem countP_withPrev (prev : Option UInt8) (bs : List UInt8) :
    ((prev :: bs.map some).zip bs).countP (fun p => wordStart p.1 p.2) =
      ByteText.wordCountFrom (prev.any ByteText.isWordByte) bs := by
  induction bs generalizing prev with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, List.zip_cons_cons, List.countP_cons, ih, ByteText.wordCountFrom]
    have hb : (some b).any ByteText.isWordByte = ByteText.isWordByte b := rfl
    rw [hb, Nat.add_comm]
    congr 1
    cases prev <;>
      simp [wordStart, blank_eq_isSpace, ByteText.isWordByte] <;> split <;> simp_all

theorem spec_words (bs : List UInt8) : (spec bs).words = ByteText.wordCount bs :=
  countP_withPrev none bs

theorem spec_append (xs ys : List UInt8) :
    spec (xs ++ ys) = join (spec xs) (spec ys) (ByteText.endsWord xs && ByteText.startsWord ys) := by
  have := ByteText.wordCount_append xs ys
  have hx := spec_words xs
  have hy := spec_words ys
  have hxy := spec_words (xs ++ ys)
  simp only [spec, join, List.count_append, List.length_append, Counts.mk.injEq, true_and,
    and_true] at *
  omega

theorem toList_foldl (chunks : List KWBytes) (acc : KWBytes) :
    (chunks.foldl (· ++ ·) acc).toBytes.toList =
      acc.toBytes.toList ++ (chunks.map fun c => c.toBytes.toList).flatten := by
  induction chunks generalizing acc with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih, KWBytes.toBytes_append, KBytes.toList_append]
    simp

end Silmaril.Proofs.Prelude.Wc
