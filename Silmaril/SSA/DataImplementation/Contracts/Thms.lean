module

public import Silmaril.SSA.DataImplementation.Contracts.Defs

import Silmaril.Proofs.SSA.DataImplementation.Contracts

/-! The open implementation contract implies the full framed source specification (I2). -/

public section

namespace SSA.Ref.DataImplementation.Values

open Nom Machine SepAlg ImplementationMaps
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W} {Z : Specs J} {D : EffAlg J}

variable (V : Values F I J) (C : Calls F J) (red : I.mach = V.machine C)

include red in
theorem spec_valid (m : ValidModel Z) {U : Specs I} {f : S.EOp} (hc : V.OpenContract C Z D U f) :
    (U.sp f).Valid (U.fresh f) :=
  Proofs.spec_valid V C red m hc

end SSA.Ref.DataImplementation.Values
