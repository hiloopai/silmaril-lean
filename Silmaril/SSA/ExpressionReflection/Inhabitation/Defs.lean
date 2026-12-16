module

public import Silmaril.SSA.Krishnaswami.Model.Consistent.Thms

/-!
# Inhabitation for pure SSA signatures

New work on the expression part of (E3) in **Neel Krishnaswami**,
*ssa-v2*, `notes/ssa.md` §§2.1, 2.7 and §5 point 3,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.ExpressionReflection

variable {S : Sig}

/-- A context is impossible when its values suffice to construct a pure empty value. -/
def Possible (Γ : Ctx S) : Prop := ¬ Nonempty (Tm S .pure Γ .zero)

/-- An assignment of inhabitation to types, respecting all pure instructions. -/
structure Support (S : Sig) where
  has : S.Ty → Prop
  unit : has .unit
  zero : ¬ has .zero
  prod (A B : S.Ty) : has (.prod A B) ↔ has A ∧ has B
  sum (A B : S.Ty) : has (.sum A B) ↔ has A ∨ has B
  pop (p : S.POp) : has (S.psrc p) → has (S.ptrg p)

/-- Use distinct names for each inhabited atom. The spare point supplies a
default even at base types without any names. -/
def Support.base (H : Support S) (X : S.Base → Type) (b : S.Base) : Type :=
  PLift (H.has (.base b)) × Option (X b)

end SSA.ExpressionReflection
