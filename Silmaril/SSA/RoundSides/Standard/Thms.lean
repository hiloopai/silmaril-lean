module

public import Silmaril.SSA.RoundSides.Keys.Thms
public import Silmaril.SSA.KrishnaswamiTokNamed.Std.TokNamed.Thms
import Silmaril.Proofs.SSA.RoundSides.Standard

/-! The standard model satisfies Neel Krishnaswami's proposed (F⁺). -/

public section

namespace SSA.Pool.RoundSides

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Even the contents of all three token maps are unique. Heap values may differ. -/
theorem tokens_equal (φ : Std.Body A) {p q : Part A (Heap A) (Std.Fml A)}
    (hp : p ∈ φ.sem) (hq : q ∈ φ.sem) : p.2 = q.2 :=
  Proofs.tokens_equal φ hp hq

variable (A) in
/-- (F⁺) for the standard SC heap. -/
theorem standard_fixedKeys : FixedKeys (Designated.SC.Std.thr A).sem := by
  intro φ p q hp hq
  unfold keys
  rw [tokens_equal φ.body hp hq]

end SSA.Pool.RoundSides
