module

public import Silmaril.Numeric.Expansion.Integration.Orient2d.Packed.Defs
public import Silmaril.Numeric.Expansion.Integration.Orient2d.Thms
public import Silmaril.Numeric.Expansion.Predicate.Packed.Thms
import Silmaril.Proofs.Numeric.Expansion.Integration.Orient2d.Packed.Correctness

/-! # Unconditional packed binary64 orientation in both product modes -/

public section

namespace Silmaril.Numeric.Expansion.Orient2d.Packed

open Silmaril.Numeric.Ieee754 (Binary64)
open Predicate.Packed (Point64)

variable {mode : ProductMode} {a b c : Point64} {r : Result Binary64}

theorem backend_laws (mode : ProductMode) : Laws (backend mode) :=
  Proofs.Numeric.Expansion.Orient2d.Packed.backend_laws mode

theorem differences_accept_iff (mode : ProductMode) (a b c : Point64) :
    (differences? (backend mode) a b c).isSome ↔
      TranslationOK a.x c.x ∧ TranslationOK a.y c.y ∧
      TranslationOK b.x c.x ∧ TranslationOK b.y c.y :=
  Proofs.Numeric.Expansion.Orient2d.Packed.differences_accept_iff mode a b c

theorem expand_spec (h : expand? (backend mode) a b c = some r) :
    Normal Integration.Packed.ops Integration.Packed.bands r.words ∧
    (∀ x ∈ r.words, Filter.Finite x) ∧ r.words.length ≤ r.stage.limit ∧
    (r.stage = .full → value Integration.Packed.ops r.words = Predicate.determinant a b c) ∧
    Integration.Packed.sign r.words = Predicate.orientation a b c :=
  Proofs.Numeric.Expansion.Orient2d.Packed.expand_spec h

theorem refine_sound (mode : ProductMode) : Predicate.Sound (refine mode) :=
  Proofs.Numeric.Expansion.Orient2d.Packed.refine_sound mode

theorem orient2d_path (mode : ProductMode) (a b c : Point64) :
    (orient2d mode a b c).map Predicate.Answer.path =
      if a.Finite ∧ b.Finite ∧ c.Finite then
        if (Predicate.Packed.filter? a b c).isSome then some .filter
        else if (expand? (backend mode) a b c).isSome then some .refinement else some .exact
      else none :=
  Proofs.Numeric.Expansion.Orient2d.Packed.orient2d_path mode a b c

theorem orient2d_spec (mode : ProductMode) (a b c : Point64) :
    (orient2d mode a b c).map Predicate.Answer.sign =
      if a.Finite ∧ b.Finite ∧ c.Finite then some (Predicate.orientation a b c) else none :=
  Predicate.Packed.orient2dWith_spec (refine_sound mode) a b c

/-- The guards may select different paths, but both modes agree on rejection and sign. -/
theorem modes_agree (a b c : Point64) :
    (orient2d .split a b c).map Predicate.Answer.sign =
      (orient2d .fused a b c).map Predicate.Answer.sign := by
  rw [orient2d_spec, orient2d_spec]

end Silmaril.Numeric.Expansion.Orient2d.Packed
