module

public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Lattice

@[expose] public section

namespace Silmaril.Formats.Email

/-- What a successful result retains, independently of which inputs are accepted.
A raw link is a reference, not the bytes it names. -/
structure Retention where
  retainsRawLink : Bool
  retainsParsed : Bool
  deriving DecidableEq, Repr

namespace Retention

def none : Retention := ⟨false, false⟩
def rawLink : Retention := ⟨true, false⟩
def parsed : Retention := ⟨false, true⟩
def parsedPlusRaw : Retention := ⟨true, true⟩

instance : Lattice Retention where
  le p q := p.retainsRawLink ≤ q.retainsRawLink ∧ p.retainsParsed ≤ q.retainsParsed
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
  le_antisymm p q h k := by
    cases p; cases q
    congr 1
    · exact le_antisymm h.1 k.1
    · exact le_antisymm h.2 k.2
  inf p q := ⟨p.retainsRawLink && q.retainsRawLink, p.retainsParsed && q.retainsParsed⟩
  sup p q := ⟨p.retainsRawLink || q.retainsRawLink, p.retainsParsed || q.retainsParsed⟩
  inf_le_left _ _ := ⟨Bool.and_le_left _ _, Bool.and_le_left _ _⟩
  inf_le_right _ _ := ⟨Bool.and_le_right _ _, Bool.and_le_right _ _⟩
  le_inf _ _ _ h k := ⟨Bool.le_and h.1 k.1, Bool.le_and h.2 k.2⟩
  le_sup_left _ _ := ⟨Bool.left_le_or _ _, Bool.left_le_or _ _⟩
  le_sup_right _ _ := ⟨Bool.right_le_or _ _, Bool.right_le_or _ _⟩
  sup_le _ _ _ h k := ⟨Bool.or_le h.1 k.1, Bool.or_le h.2 k.2⟩

instance : BoundedOrder Retention where
  top := parsedPlusRaw
  bot := none
  le_top _ := ⟨le_top (α := Bool), le_top (α := Bool)⟩
  bot_le _ := ⟨bot_le (α := Bool), bot_le (α := Bool)⟩

instance (p q : Retention) : Decidable (p ≤ q) :=
  inferInstanceAs (Decidable (p.retainsRawLink ≤ q.retainsRawLink ∧ p.retainsParsed ≤ q.retainsParsed))

end Retention

end Silmaril.Formats.Email
