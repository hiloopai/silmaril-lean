module

public import Silmaril.SSA.IndexedProducts.Defs
public import Mathlib.Order.Setoid.Basic

/-! # Exact expansion quotients -/

@[expose] public section

namespace Silmaril.SSA.IndexedProducts.Split

variable {R N : Type*} (s : Split R N)

/-- Only equality of expanded syntax is quotiented out. -/
abbrev Classes := Quotient (Setoid.ker s.expand)

def classOf (r : R) : s.Classes := Quotient.mk _ r

def equiv : s.Classes ≃ N :=
  Setoid.quotientKerEquivOfRightInverse s.expand s.quote s.expand_quote

@[simp] theorem equiv_classOf (r : R) : s.equiv (s.classOf r) = s.expand r := rfl

theorem equiv_symm_apply (x : N) : s.equiv.symm x = s.classOf (s.quote x) := rfl

theorem classOf_eq_iff (r t : R) : s.classOf r = s.classOf t ↔ s.expand r = s.expand t :=
  Quotient.eq

@[simp] theorem quote_expand_class (r : R) : s.classOf (s.quote (s.expand r)) = s.classOf r :=
  s.equiv.symm_apply_apply (s.classOf r)

/-- Compare two spellings of the same normal forms via their exact quotients. -/
def compare {R' : Type*} (t : Split R' N) : s.Classes ≃ t.Classes :=
  s.equiv.trans t.equiv.symm

theorem compare_trans {R' R'' : Type*} (t : Split R' N) (u : Split R'' N) :
    (s.compare t).trans (t.compare u) = s.compare u :=
  Equiv.ext fun x => congrArg u.equiv.symm (t.equiv.apply_symm_apply (s.equiv x))

end Silmaril.SSA.IndexedProducts.Split
