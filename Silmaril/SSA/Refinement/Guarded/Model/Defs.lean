module

public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqPool.Thms
public import Silmaril.SSA.Refinement.NoFault.Validity.Thms

/-!
# Typed five-observation equality on interpreted SC pools

**Neel Krishnaswami**, *ssa-v2*, concurrent refinement §§4.3, 4.12 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

/-- Keep both return and stop guarantees through contexts. The comparison
checks complete pools, observer reachability, autonomous divergence, infinite
marked interaction and joint deadlock at a common observer endpoint. -/
def Rel (T : ThrModel I.toInterpretation) {X : Type} [Nominal 𝔸 X]
    (Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml))
    (D : Finset 𝔸) (c c' : T.Tr X) (p : Part 𝔸 W T.Fml) : Prop :=
  I.Mt.SafeDRev T.sem Q Sp D c p ∧ I.Mt.SafeDRev T.sem Q Sp D c' p ∧
    NoFault.EquivS I.Mt T.sem Sp D c c' p

end Ref.Guarded

end SSA.Interpreted
