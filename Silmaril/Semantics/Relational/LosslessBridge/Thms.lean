module

public import Silmaril.Semantics.Relational.LosslessBridge.Defs

/-! Laws for the fixed-byte lawful table-encoding bridge. -/

@[expose] public section

namespace Silmaril.Relational.FormatRelation

universe u

open Silmaril.Formats
open Silmaril.Formats.Compression

variable {Table : Type u}

/-- The code obtained from a lawful relation is lawful. -/
theorem toLossless_lawful (relation : FormatRelation Table) (lawful : Lawful relation) :
    (toLossless relation lawful).rel.Lawful := by
  exact (toLossless relation lawful).lawful

/-- Converting a `Lossless` code to a structured-byte relation and back preserves it. -/
theorem toLossless_ofLossless (code : Lossless Table) :
    toLossless (ofLossless code) code.lawful = code := by
  apply Lossless.ext
  funext stored table
  simp [toLossless, ofLossless]

/-- Converting a lawful structured-byte relation to a code and back preserves it. -/
theorem ofLossless_toLossless (relation : FormatRelation Table) (lawful : Lawful relation) :
    ofLossless (toLossless relation lawful) = relation := by
  funext bytes table
  simp [ofLossless, toLossless]

/-- The structured-byte lawfulness predicate is equivalent to the code's lawfulness. -/
theorem lawful_of_toLossless (relation : FormatRelation Table) (lawful : Lawful relation) :
    (toLossless relation lawful).rel.Lawful := by
  exact (toLossless relation lawful).lawful

def toLosslessEquiv : LawfulEncoding Table ≃ Lossless Table where
  toFun relation := toLossless relation.1 relation.2
  invFun code := lawfulEncoding (ofLossless code) (by
    intro bytes table table' left right
    exact code.lawful left right)
  left_inv relation := by
    apply Subtype.ext
    exact ofLossless_toLossless relation.1 relation.2
  right_inv code := toLossless_ofLossless code

@[simp] theorem toLosslessEquiv_apply (relation : LawfulEncoding Table) :
    toLosslessEquiv relation = toLossless relation.1 relation.2 := rfl

@[simp] theorem toLosslessEquiv_symm_apply (code : Lossless Table) :
    toLosslessEquiv.symm code = lawfulEncoding (ofLossless code) (by
      intro bytes table table' left right
      exact code.lawful left right) := rfl

end Silmaril.Relational.FormatRelation
