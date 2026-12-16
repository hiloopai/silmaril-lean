module

public import Silmaril.SSA.DataImplementation.Rules.Defs
import Silmaril.Proofs.SSA.DataImplementation.Rules

/-!
# Exact theory transport for Neel Krishnaswami's sequential calculus

The source of (H1)–(H3) is *ssa-v2*, notes/lab-assertions.md §7 and
notes/lab-assertions-theory.md §7.1. The induction over the port's
four judgments with changing types and logical sorts is new.
-/

public section

namespace SSA.Ref.DataImplementation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W} {V : Values F I J}
  {E : EffAlg I} {D : EffAlg J} {G : Effects V E D} {C : Calls F J} {U : Specs I} {Z : Specs J}

/-- Both modes, region and label typing, and exact region and label equations.
The target proof uses the original `Der` rules. -/
theorem Rules.preserve (H : Rules G C U Z) {j : Judg I E} (d : Der U E j) :
    Der Z D (G.judgement C j) :=
  Proofs.preserve H d

/-- A representation map on the image signature may follow the change
of types. This allows a separate change of resource predicates. -/
theorem Rules.represent (H : Rules G C U Z)
    {R : ImplementationMaps.Syntax J} {D' : EffAlg J} {Z' : Specs J}
    {K : ImplementationMaps.Effects R D D'} (hK : ImplementationMaps.Rules K Z Z')
    {j : Judg I E} (d : Der U E j) :
    Der Z' D' (K.judgement (G.judgement C j)) :=
  ImplementationMaps.preserve hK (H.preserve d)

end SSA.Ref.DataImplementation
