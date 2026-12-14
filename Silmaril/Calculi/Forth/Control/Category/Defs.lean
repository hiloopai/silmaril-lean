module

public import Silmaril.Calculi.Forth.Control.Defs
public import Silmaril.Calculi.Forth.Effects.Spec
public import Silmaril.Calculi.ForspControlCategory.Category.Thms

/-! # Tagged Forth interfaces over the existing SSA port category -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control

open ForspControlCategory (Port Arrow)

variable {α Φ W : Type} {m n : Nat}

def frame (xs : List (Cell α)) (i : Port α W m) : Store α W :=
  ⟨.jump i.1.val i.2.1 :: xs, i.2.2⟩

/-- The relation induced by a program at its tagged interface. -/
def targetRel (rel : Spec α Φ W) (p : Program α Φ) (m n : Nat) : Arrow α W m n :=
  .ofRel {io | Effects.Exec rules rel (.start p (frame [] io.1).stack io.1.2.2) (.ok (frame [] io.2))}

/-- On valid inputs every successful store is in frame. All suffixes
give exactly the same relation. The program may also fault or block. -/
def Realizes (rel : Spec α Φ W) (p : Program α Φ) (f : Arrow α W m n) : Prop :=
  ∀ xs i out, Effects.Exec rules rel (.start p (frame xs i).stack i.2.2) (.ok out) ↔
    ∃ j, (i, j) ∈ f.rel ∧ out = frame xs j

end Silmaril.Calculi.Forth.Control
