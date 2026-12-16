module

public import Silmaril.SSA.DataImplementation.HeapExample.Defs

import Silmaril.Proofs.SSA.DataImplementation.HeapExample

/-! A model on the standard heap with two extra sorts and an exact implementation equation. -/

public section

namespace SSA.Ref.DataImplementation.HeapExample

open Nom SepAlg Machine
open ImplementationMaps (input ValidModel)

/-- All four heap operations, the scheduler and echo meet the open contract. -/
theorem open_contract (f : source.EOp) :
    values.OpenContract calls (Std.specs ℕ) (HeapTypicality.effects ℕ) specs f :=
  Proofs.open_contract f

theorem echo_step (x : model.ty data) (w : Heap ℕ) :
    model.mach.step ⟨none, x⟩ w = some {Res.mk ∅ (x, w)} :=
  Proofs.echo_step x w

theorem equation_image :
    Der (Std.specs ℕ) (HeapTypicality.effects ℕ) (.eqReg (values.label (.arr data .emp Fx.one))
      (values.term calls calling) (values.term calls returning) (values.assn .emp)) :=
  Proofs.equation_image

theorem safe_calling (P : Assn model [data]) : SafeReg calling P :=
  Proofs.safe_calling P

theorem valid : ValidModel specs :=
  Proofs.valid

end SSA.Ref.DataImplementation.HeapExample
