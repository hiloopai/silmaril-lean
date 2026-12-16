module

public import Silmaril.SSA.KrishnaswamiSyntax.Ref.Model.Thms

/-!
# Changing where a signature designates its flip

Silmaril adapters for Neel Krishnaswami's *ssa-v2*, `lean/SSA/Generic/Calculus/Ref/Model.lean`
at `146c6de8f986ac823e6d6bff7aee3a5f86d5a283`. See `docs/ssa/ssa-v2/krishnaswami-syntax.md`.
-/

@[expose] public section

namespace SSA

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

/-- Designate a flip in an earlier interpretation. The choice has no step law here. -/
abbrev Ref.Interpretation.designate (I : Ref.Interpretation 𝔸 S W) (f : S.Flip) :
    Interpreted.Ref.Interpretation 𝔸 S W where
  base := I.base
  nom := I.nom
  pop := I.pop
  pop_smul := I.pop_smul
  loc := I.loc
  ofName := I.ofName
  ofName_smul := I.ofName_smul
  flip := f

/-- Drop just the designation. -/
abbrev Interpreted.Ref.Interpretation.forgetFlip (I : Interpreted.Ref.Interpretation 𝔸 S W) :
    _root_.SSA.Ref.Interpretation 𝔸 S W where
  base := I.base
  nom := I.nom
  pop := I.pop
  pop_smul := I.pop_smul
  loc := I.loc
  ofName := I.ofName
  ofName_smul := I.ofName_smul

theorem Ref.Interpretation.forgetFlip_designate (I : Ref.Interpretation 𝔸 S W) (f : S.Flip) :
    (I.designate f).forgetFlip = I := rfl

theorem Interpreted.Ref.Interpretation.designate_forgetFlip
    (I : Interpreted.Ref.Interpretation 𝔸 S W) : I.forgetFlip.designate I.flip = I := rfl

/-- Regroup the fields of the earlier model, keeping the same machine and flip law. -/
abbrev Ref.ModelD16.interpreted (M : Ref.ModelD16 𝔸 S W) : Interpreted.Ref.Model 𝔸 S W where
  toInterpretation := M.toInterpretation.designate M.flip
  mach := M.mach
  flip_step := M.flip_step

/-- Use an interpreted model with the earlier judgments. -/
abbrev Interpreted.Ref.Model.flat (M : Interpreted.Ref.Model 𝔸 S W) : Ref.ModelD16 𝔸 S W :=
  Ref.ModelD16.ofInterpretation M.toInterpretation.forgetFlip M.mach M.flip M.flip_step

theorem Ref.ModelD16.flat_interpreted (M : Ref.ModelD16 𝔸 S W) : M.interpreted.flat = M := rfl

theorem Interpreted.Ref.Model.interpreted_flat (M : Interpreted.Ref.Model 𝔸 S W) :
    M.flat.interpreted = M := rfl

end SSA
