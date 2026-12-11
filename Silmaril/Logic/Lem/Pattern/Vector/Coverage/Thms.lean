module

public import Silmaril.Logic.Lem.Pattern.Vector.Coverage.Defs
public import Silmaril.Logic.Lem.Pattern.NominalNat.Adapter
import Silmaril.Proofs.Logic.Lem.Pattern.Vector.Coverage

/-! # Index routes for the numeric projections in a linked frame -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Vector
open Core Datatype.Adapter
open Numeric (vectorHead)
variable {base D : TypeModel} {F : Fragment} {n : Nat}

theorem bounded (k ν δ xs ys) (h : ∀ j, Coverage.Same k (xs j) (ys j)) :
    Coverage.Same k (read base ν δ xs) (read base ν δ ys) :=
  Proofs.bounded k ν δ xs ys h

def reader (base : TypeModel) : Coverage.BoundedReader (Numeric.Vector.types base) vectorHead :=
  ⟨read base, bounded⟩

/-- Only the reserved vector head changes. -/
def table (T : Coverage.Table D) (e : D = Numeric.Vector.types base) : Coverage.Table D :=
  { T with
    lookup c := if c == vectorHead then none else T c
    indexed c := if h : c = vectorHead then some (h.symm ▸ e.symm ▸ reader base) else T.indexed c }

variable [O : @Observations (Numeric.Vector.types base)] {M : @Model (Numeric.Vector.types base) F}
  (h : O.named vectorHead = read base) (V : @Includes (Numeric.Vector.types base) _ _ M (Numeric.Vector.model base))

include h in
theorem indexed (a : Ty n) : letI := Numeric.Vector.types base; Indexed (Numeric.Vector.family V a) :=
  Proofs.indexed h V a

include h in
theorem info_indexed {a : Ty n} {v : @VectorInfo (Numeric.Vector.types base) O _ _ M a}
    (e : Numeric.Vector.info? V a = some v) : letI := Numeric.Vector.types base; Indexed v.family :=
  Proofs.info_indexed h V e

def info? (a : Ty n) : letI := Numeric.Vector.types base; Option (VectorInfo M a) :=
  letI := Numeric.Vector.types base
  match e : Numeric.Vector.info? V a with
  | none => none
  | some v => some ⟨withRoutes v.family (info_indexed h V e), v.width, v.type_eq⟩

variable {f : Elaboration.Frame} (v : Linker.ImportAt f (Numeric.Vector.model base))
  (T : Coverage.Table f.types) {s : TypeModel} (scalars : f.types = Library.Scalar.types s)

def infoAt (a : Ty n) :
    letI := Coverage.observations (Library.Strings.Patterns.table (NominalNat.table (table T v.types) scalars) scalars)
    Option (@VectorInfo f.types _ _ _ f.runtime a) := by
  obtain ⟨e, V⟩ := v
  cases f; cases e
  letI := Coverage.observations (Library.Strings.Patterns.table (NominalNat.table (table T rfl) scalars) scalars)
  exact info? (by rw [Coverage.unfolding]; rfl) V a

end Silmaril.Logic.Lem.Pattern.Vector
