module

public import Silmaril.Formats.Unicode.CodePoint.Defs
import Silmaril.Proofs.Formats.Unicode.CodePoint

/-!
# Code points, surrogates and scalar values: lemmas

* `CodePoint.ofChar` is injective and never a surrogate; `CodePoint.toChar?` is its partial
  inverse, `none` exactly on surrogates (`toChar?_eq_some_iff`, `toChar?_eq_none_iff`);
* `toScalars?` succeeds exactly on embedded scalar strings (`toScalars?_eq_some_iff`) and fails
  exactly when a surrogate is present (`toScalars?_eq_none_iff`); `toScalarsLossy` agrees with
  it where it succeeds;
* `PairFree`: unfolding lemmas, closure under append when the junction is not a pair
  (`pairFree_append`), and every scalar string is pair-free (`pairFree_map_ofChar`);
* `supplementary_bounds`: a surrogate pair stands for a code point in `10000..10FFFF`.
-/

@[expose] public section

namespace Silmaril.Formats.Unicode

theorem isScalar_char (c : Char) : IsScalar c.toNat :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.isScalar_char c

theorem toNat_charOfNat {n : Nat} (h : IsScalar n) : (Char.ofNat n).toNat = n :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.toNat_charOfNat h

theorem isScalar_iff {n : Nat} (h : n < 0x110000) : IsScalar n ↔ ¬ IsSurrogate n :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.isScalar_iff h

@[simp] theorem CodePoint.val_ofChar (c : Char) : (CodePoint.ofChar c).val = c.toNat :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.val_ofChar c

theorem CodePoint.ext {a b : CodePoint} (h : a.val = b.val) : a = b :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.ext h

theorem CodePoint.ofChar_injective : Function.Injective CodePoint.ofChar :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.ofChar_injective

theorem CodePoint.not_isSurrogate_ofChar (c : Char) : ¬ (CodePoint.ofChar c).IsSurrogate :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.not_isSurrogate_ofChar c

@[simp] theorem CodePoint.toChar?_ofChar (c : Char) : (CodePoint.ofChar c).toChar? = some c :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.toChar?_ofChar c

theorem CodePoint.toChar?_eq_some_iff {cp : CodePoint} {c : Char} :
    cp.toChar? = some c ↔ cp = CodePoint.ofChar c :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.toChar?_eq_some_iff

theorem CodePoint.toChar?_eq_none_iff {cp : CodePoint} : cp.toChar? = none ↔ cp.IsSurrogate :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.toChar?_eq_none_iff

theorem toScalars?_eq_some_iff {cps : List CodePoint} {cs : List Char} :
    toScalars? cps = some cs ↔ cps = cs.map CodePoint.ofChar :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.toScalars?_eq_some_iff

theorem toScalars?_map_ofChar (cs : List Char) : toScalars? (cs.map CodePoint.ofChar) = some cs :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.toScalars?_map_ofChar cs

theorem toScalars?_eq_none_iff {cps : List CodePoint} :
    toScalars? cps = none ↔ ∃ cp ∈ cps, cp.IsSurrogate :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.toScalars?_eq_none_iff

theorem toScalarsLossy_map_ofChar (cs : List Char) :
    toScalarsLossy (cs.map CodePoint.ofChar) = cs :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.toScalarsLossy_map_ofChar cs

theorem toScalarsLossy_of_toScalars? {cps : List CodePoint} {cs : List Char}
    (h : toScalars? cps = some cs) : toScalarsLossy cps = cs :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.toScalarsLossy_of_toScalars? h

theorem pairFree_cons_cons {a b : CodePoint} {cps : List CodePoint} :
    PairFree (a :: b :: cps) ↔
      ¬ (IsHighSurrogate a.val ∧ IsLowSurrogate b.val) ∧ PairFree (b :: cps) :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.pairFree_cons_cons

theorem pairFree_cons_iff {a : CodePoint} {l : List CodePoint} :
    PairFree (a :: l) ↔
      (∀ b ∈ l.head?, ¬ (IsHighSurrogate a.val ∧ IsLowSurrogate b.val)) ∧ PairFree l :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.pairFree_cons_iff

theorem pairFree_tail {a : CodePoint} {cps : List CodePoint} (h : PairFree (a :: cps)) :
    PairFree cps :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.pairFree_tail h

theorem pairFree_append {a b : List CodePoint} (ha : PairFree a) (hb : PairFree b)
    (hj : ∀ x ∈ a.getLast?, ∀ y ∈ b.head?, ¬ (IsHighSurrogate x.val ∧ IsLowSurrogate y.val)) :
    PairFree (a ++ b) :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.pairFree_append ha hb hj

theorem pairFree_map_ofChar (cs : List Char) : PairFree (cs.map CodePoint.ofChar) :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.pairFree_map_ofChar cs

theorem supplementary_bounds {hi lo : Nat} (hh : IsHighSurrogate hi) (hl : IsLowSurrogate lo) :
    0x10000 ≤ supplementary hi lo ∧ supplementary hi lo < 0x110000 :=
  Silmaril.Proofs.Formats.Unicode.CodePoint.supplementary_bounds hh hl

end Silmaril.Formats.Unicode

end
