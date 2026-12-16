module

public import Silmaril.SSA.ResourceLaws.Loop.Thms
public import Silmaril.SSA.FixIgnores.HeapExample.Thms

import Silmaril.Proofs.SSA.ResourceLaws.Cell

/-! Neel Krishnaswami's base calculus §4.9. New derivations for the
nondeterministic cell loop. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResourceLaws

open Nom Ref BaseStructure SSA.Std Silmaril.SSA.FixIgnores Silmaril.SSA.FixIgnores.HeapExample

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {sg : Specs (model 𝔸)}

/-- The actual M9 premise for the standard two-round loop. No signature equation is used. -/
theorem cell_premise (sg : Specs (model 𝔸)) :
    Der sg (HeapTypicality.effects 𝔸) (.eqLab (.prod invariant invariant)
      (onBack owns body) (hv owns (onBack owns body)) invariant) :=
  Proofs.cell_premise sg

/-- Both iterations of the nondeterministic cell example in the base equational calculus. -/
theorem cell_loop (sg : Specs (model 𝔸)) :
    Der sg (HeapTypicality.effects 𝔸) (.eqLab invariant
      (.fix .stoup body) (hv owns (.fix .stoup body)) invariant) :=
  Proofs.cell_loop sg

end SSA.ResourceLaws
