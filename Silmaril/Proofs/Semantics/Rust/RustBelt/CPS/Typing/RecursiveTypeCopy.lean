module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Copy.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Copy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Packed RecursiveBody
open Iris

variable {GF : BundledGFunctors} [TypeG GF]

theorem interp_copy {body : RecursiveBody} (copy : body.Copyable)
    (self : PackedType GF) (selfCopy : PackedCopy self) : PackedCopy (body.interp self) := by
  refine Copyable.rec
    (motive_1 := fun ty _ => PackedCopy (ty.interp self))
    (motive_2 := fun types _ => ∀ ty ∈ interpList self types, PackedCopy ty)
    selfCopy unit_copy (packed_copy_of_layout intLayout) (packed_copy_of_layout boolLayout)
    (fun κ pointee => shr_copy κ (pointee.interp self))
    (fun _ copies => product_copy _ copies)
    (fun _ copies => sum_copy _ copies) ?_ ?_ copy
  · simp [interpList]
  · intro head rest _ _ headCopy restCopy ty present
    rcases List.mem_cons.mp present with same | inRest
    · exact same.symm ▸ headCopy
    · exact restCopy ty inRest

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody
