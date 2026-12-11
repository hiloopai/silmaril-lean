module

public import Silmaril.Logic.Lem.Library.Word.Dimension

/-! # Selecting nominal word widths without changing the length interpretation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word

/-- The user supplies a positive interpretation of the length parameter.
Only distinct, explicitly requested names in the pinned library are installed. -/
def Profile.Valid (P : Profile) (ns : List Nat) : Prop :=
  ns ≠ [] ∧ ns.Nodup ∧ ∀ n ∈ ns, n ∈ widths ∧ P.admits n = true
  deriving Decidable

structure Configuration where
  base : Profile
  sizes : List Nat
  valid : base.Valid sizes

/-- A rejected request is an error. It cannot silently become the
automatic single-width policy. -/
def Profile.select (P : Profile) (ns : List Nat) : Elaboration.Check Configuration :=
  if h : P.Valid ns then .ok ⟨P, ns, h⟩
  else Elaboration.reject default "expected distinct, admitted Machine_word widths and a nonempty selection"

namespace Configuration

/-- Restrict nominal admission. The length of every type, including every
non-nominal type, is still the length chosen by the supplied profile. -/
def profile (c : Configuration) : Profile where
  width := c.base.width
  positive := c.base.positive
  admits := c.sizes.contains
  size n pos seen := c.base.size n pos (c.valid.2.2 n (List.contains_iff_mem.mp seen)).2

def heads (c : Configuration) : List Core.TypeCtor :=
  c.sizes.map fun n => Scalar.head ["Machine_word"] ("ty" ++ toString n)

end Configuration
end Silmaril.Logic.Lem.Library.Word
