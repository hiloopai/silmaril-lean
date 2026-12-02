module

public import Silmaril.Prelude.Bits.Packed.Defs
import Silmaril.Proofs.Prelude.Bits.Packed

/-! # Packed bit leaves: laws

The mask rounds reverse the bits of each octet (`testBit_brev`); windows and concatenation
return the canonical packed value of the requested bits (`Packed.Repr`), and a canonical value
is determined by its bits (`repr_unique`). Proofs are in `Silmaril.Proofs.Prelude.Bits.Packed`.
-/

@[expose] public section

namespace Silmaril.KBits.Packed

/-- Positions are an involution: logical bit `i` sits at `pos i` and vice versa. -/
theorem pos_pos (j : Nat) : pos (pos j) = j := Proofs.Prelude.Bits.pos_pos j

/-- `brev k` reverses the bits inside each of the low `k` octets and clears the rest. -/
theorem testBit_brev (k v j : Nat) :
    (brev k v).testBit j = (decide (j < 8 * k) && v.testBit (pos j)) :=
  Proofs.Prelude.Bits.testBit_brev k v j

/-- A window holds the requested bits and zero padding (arbitrary, unaligned `off` and `w`). -/
theorem repr_window (v off w : Nat) : Repr w (fun i => pbit v (off + i)) (window v off w) :=
  Proofs.Prelude.Bits.repr_window v off w

/-- Concatenation of canonical values is canonical and holds both bit sequences. -/
theorem repr_cat {wa wb : Nat} {f g : Nat → Bool} {a b : Nat} (ha : Repr wa f a)
    (hb : Repr wb g b) :
    Repr (wa + wb) (fun i => if i < wa then f i else g (i - wa)) (cat wa a wb b) :=
  Proofs.Prelude.Bits.repr_cat ha hb

theorem repr_ofList (bs : List Bool) : Repr bs.length (fun i => bs.getD i false) (ofList bs) :=
  Proofs.Prelude.Bits.repr_ofList bs

/-- The list view of a bit list's packed value is that list. -/
theorem toList_ofList (bs : List Bool) : toList bs.length (ofList bs) = bs :=
  Proofs.Prelude.Bits.toList_ofList bs

/-- The list view of a canonical value. -/
theorem toList_of_repr {w : Nat} {f : Nat → Bool} {x : Nat} (hx : Repr w f x) :
    toList w x = (List.range w).map f :=
  Proofs.Prelude.Bits.toList_of_repr hx

/-- Canonical values are equal exactly when their bits are: canonical equality is `Nat`
equality. -/
theorem repr_unique {w : Nat} {f g : Nat → Bool} {x y : Nat} (hx : Repr w f x)
    (hy : Repr w g y) (hfg : ∀ i, i < w → f i = g i) : x = y :=
  Proofs.Prelude.Bits.repr_unique hx hy hfg

theorem canonical_of_repr {w : Nat} {f : Nat → Bool} {x : Nat} (hx : Repr w f x) :
    Canonical w x :=
  Proofs.Prelude.Bits.canonical_of_repr hx

/-- A canonical value of `w` bits fits in `octets w` octets. -/
theorem lt_of_repr {w : Nat} {f : Nat → Bool} {x : Nat} (hx : Repr w f x) :
    x < 2 ^ (8 * octets w) :=
  Proofs.Prelude.Bits.lt_of_repr hx

end Silmaril.KBits.Packed
