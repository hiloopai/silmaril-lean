module

public import Silmaril.Calculi.ForspControl.Thms
public import Silmaril.Calculi.ForspTyped.Partial.Thms

/-! # The boxed interface to λSSA control flow -/

@[expose] public section
namespace Silmaril.Calculi.ForspControlCategory

open ForspControl
open Silmaril.Isotope.LambdaSSA (Region)
open Silmaril.Isotope.LambdaSSA.Semantics (Env)

variable {α Φ W : Type}

/-- Extra primitive faults are harmless for finite success. Any other
extra reply could change the control flow or forge a result. -/
structure Exact (rel : Spec α Φ W) (input : Env α) (instr : Instr α Φ W) : Prop where
  supports : Supports rel input instr
  replies : ∀ {p st act y}, rel p st (act, y) →
    spec input instr p st (act, y) ∨ ∃ err, act = .fail err

/-- Consume the boxed argument at lexical level zero. The ambient inputs
are read-only and start at index one inside the region. -/
def entry (r : Region Φ) : Code α Φ := bindOne 0 (region 1 r)

end Silmaril.Calculi.ForspControlCategory
