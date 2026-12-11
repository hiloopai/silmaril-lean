module

public import Silmaril.Numeric.Ieee754.Defs
public import Silmaril.Numeric.Unum.TypeI.Enclosure.Defs

/-! # Embedding binary interchange data in Type I words -/

@[expose] public section

namespace Silmaril.Numeric.Unum.TypeI

open Ieee754

/-- Capacity for copying the two fields without changing either width. -/
def Env.fits (E : Env) (F : Std.Interchange) : Prop :=
  F.w ≤ 2 ^ E.es ∧ F.t ≤ 2 ^ E.fs

instance (E : Env) (F : Std.Interchange) : Decidable (E.fits F) :=
  inferInstanceAs (Decidable (F.w ≤ 2 ^ E.es ∧ F.t ≤ 2 ^ E.fs))

def Env.forFormat (F : Std.Interchange) : Env := ⟨Nat.clog 2 F.w, Nat.clog 2 F.t⟩

theorem Env.forFormat_fits (F : Std.Interchange) : (forFormat F).fits F :=
  ⟨Nat.le_pow_clog (by decide) F.w, Nat.le_pow_clog (by decide) F.t⟩

namespace Word

/-- At full widths the top magnitude denotes infinity or NaN. -/
def special (E : Env) (sign ubit : Bool) : Word E :=
  ⟨sign, 2 ^ E.es, 2 ^ E.fs, 2 ^ (2 ^ E.es) - 1, 2 ^ (2 ^ E.fs) - 1, ubit,
    ⟨Nat.two_pow_pos _, le_rfl⟩, ⟨Nat.two_pow_pos _, le_rfl⟩,
    Nat.sub_lt (Nat.two_pow_pos _) (by decide), Nat.sub_lt (Nat.two_pow_pos _) (by decide)⟩

/-- Copy finite fields, including the zero sign. Recode infinities and retain
only the signaling class of IEEE NaNs. This is a format translation without flags. -/
def ofBinary {E : Env} {F : Std.Interchange} (h : E.fits F) (x : Binary F) : Word E :=
  let b := x.fields
  if b.exp = F.expMax then
    if b.frac = 0 then special E b.sign false
    else special E (!b.frac.testBit (F.t - 1)) true
  else
    ⟨b.sign, F.w, F.t, b.exp, b.frac, false, ⟨le_trans (by decide) F.hw, h.1⟩, ⟨F.ht, h.2⟩,
      Nat.mod_lt _ (Nat.two_pow_pos _), Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- A representation contract stronger than equality of numeric observations. -/
def Represents {E : Env} (y : Word E) : Std.Datum → Prop
  | .fin s m => y.kind = .point ∧ y.sign = s ∧ y.near.toRat = m
  | .inf s => y.kind = .infinity ∧ y.sign = s
  | .nan signaling => y.kind = .nan ∧ y.sign = signaling

end Word
end Silmaril.Numeric.Unum.TypeI
