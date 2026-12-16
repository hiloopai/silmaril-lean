module

public import Silmaril.SSA.DataImplementation.Validity.Thms

/-!
# Validating a sequential rewrite by a target derivation

Corollaries of H4 in Neel Krishnaswami's *ssa-v2*, base §7.
See `NOTICES/KrishnaswamiSSA`. Fix the target model and its reduct.
Both source programs must be safe on the framed inputs of the comparison.
Neither a source equation table nor a translation of all its axioms is
needed to validate one equation semantically.
-/

public section

namespace SSA.Ref.DataImplementation.Values

open ImplementationMaps (ValidModel)
open Silmaril.SSA.SpawnLaws (Sequential)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W} (V : Values F I J) (C : Calls F J)
  {Z : Specs J} {D : EffAlg J} {Γ : Ctx S} {l k : S.LTy} {L : LTyR I Γ l}

/-- Check one region rewrite with an exact target proof, including both
partial typings and agreement under every source frame. -/
theorem validate_region (red : I.mach = V.machine C) (m : ValidModel Z)
    {r s : RTm I Γ l .reg} {P : Assn I Γ} (hr : Sequential r) (hs : Sequential s)
    (sr : SafeReg r P) (ss : SafeReg s P)
    (d : Der Z D (.eqReg (V.label L) (V.term C r) (V.term C s) (V.assn P))) :
    EqReg L r s P :=
  (V.region_eq_iff C red m.equivariant m.noInvent m.w1 hr hs sr ss).mpr
    (Der.sound m.equivariant m.noInvent m.w1 m.w2 m.specs m.axioms d)

/-- Check a label rewrite at all admitted entries of the source record.
The result is semantic and carries no effect promises. -/
theorem validate_label (red : I.mach = V.machine C) (m : ValidModel Z)
    {t u : RTm I Γ l (.lab k)} {M : LTyR I Γ k} (ht : Sequential t) (hu : Sequential u)
    (st : SafeLab t M) (su : SafeLab u M)
    (d : Der Z D (.eqLab (V.label L) (V.term C t) (V.term C u) (V.label M))) :
    EqLab L t u M :=
  (V.label_eq_iff C red m.equivariant m.noInvent m.w1 ht hu st su).mpr
    (Der.sound m.equivariant m.noInvent m.w1 m.w2 m.specs m.axioms d)

end SSA.Ref.DataImplementation.Values
