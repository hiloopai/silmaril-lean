module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Source

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Proofs
open Elaboration

private theorem action_file {t s d u jobs} (a : Action t s d u jobs) : u.sourceFile = s.sourceFile := by
  cases a <;> rfl

theorem file_origin {t s ds u jobs} (h : Layout t s ds u jobs) : u.sourceFile = s.sourceFile := by
  induction h with
  | done => rfl
  | step act _ ih =>
    rw [ih]
    exact action_file act
  | nest _ _ _ _ ih => exact ih

theorem chain_origin {t reg w fs out v} (c : Chain reg w fs out v) (h : c.Typed t) :
    c.sources? = some fs := by
  induction c with
  | nil => rfl
  | @cons _ _ f _ _ _ _ s rest ih =>
    have first : s.source? = some f := file_origin h.1.layout
    simp [Chain.sources?, first, ih h.2]

end Silmaril.Logic.Lem.Reconstruction.Expression.Proofs
