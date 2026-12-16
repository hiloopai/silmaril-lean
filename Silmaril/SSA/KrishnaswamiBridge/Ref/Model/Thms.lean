module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Model.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Sig.Des.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Model.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

@[expose] public section

namespace SSA

open Nom

open Ref in
/-- **The interpretation of a signature** (plan decision 58): the types and the values, with no
machine.  The states `W`, the algebra of parts, are a parameter: no field names them, and the
trees and the assertions of an interpretation are over them. -/
structure Ref.Interpretation (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (S : Sig) (W : Type)
    [NomSepAlg 𝔸 W] where
  /-- the set of each base type -/
  base : S.Base → Type
  [nom : ∀ b, Nominal 𝔸 (base b)]
  /-- the meaning of each pure instruction -/
  pop : (p : S.POp) → TyDen base (S.psrc p) → TyDen base (S.ptrg p)
  /-- it is equivariant -/
  pop_smul : ∀ (p : S.POp) (π : FinPerm 𝔸) (a : TyDen base (S.psrc p)), pop p (π • a) = π • pop p a
  /-- the base type `Loc` -/
  loc : S.Base
  /-- a name as an element of `⟦Loc⟧` -/
  ofName : 𝔸 → base loc
  ofName_smul : ∀ (π : FinPerm 𝔸) (l : 𝔸), ofName (π l) = π • ofName l

open Ref in
/-- A model of a signature (note 5.1), without its requirements (I0)–(I8), which are
separate properties: an interpretation, and a machine for its actions. -/
structure Ref.Structured.Model (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (S : Sig) (W : Type)
    [NomSepAlg 𝔸 W] extends Ref.Interpretation 𝔸 S W where
  /-- the step of each action -/
  mach : Machine 𝔸 (actSigOf S base) W
  /-- the designated action `flip : 1 → 1 + 1` (notes/concurrent/ghost.md, "The operations") -/
  flip : S.Flip
  /-- the step of `flip`: either injection, the state as it was, no name -/
  flip_step : ∀ (a : TyDen base (S.esrc flip.op)) (w : W),
    mach.step ⟨flip.op, a⟩ w =
      some {o | o = Res.mk ∅ (flip.inl base, w) ∨ o = Res.mk ∅ (flip.inr base, w)}

instance Ref.Interpretation.instNominalBase {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig}
    {W : Type} [NomSepAlg 𝔸 W] (J : Ref.Interpretation 𝔸 S W) (b : S.Base) :
    Nominal 𝔸 (J.base b) := J.nom b

namespace Ref

/-! ## Silmaril conversions for the existing model API -/

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

/-- Forget the machine and the choice action. -/
abbrev ModelD16.toInterpretation (I : ModelD16 𝔸 S W) : Interpretation 𝔸 S W where
  base := I.base
  nom := I.nom
  pop := I.pop
  pop_smul := I.pop_smul
  loc := I.loc
  ofName := I.ofName
  ofName_smul := I.ofName_smul

/-- Group the interpretation fields of a model. -/
abbrev ModelD16.structured (I : ModelD16 𝔸 S W) : Structured.Model 𝔸 S W where
  toInterpretation := I.toInterpretation
  mach := I.mach
  flip := I.flip
  flip_step := I.flip_step

/-- Use a structured model with all the existing judgments. -/
abbrev Structured.Model.flat (I : Structured.Model 𝔸 S W) : ModelD16 𝔸 S W where
  base := I.base
  nom := I.nom
  pop := I.pop
  pop_smul := I.pop_smul
  mach := I.mach
  flip := I.flip
  flip_step := I.flip_step
  loc := I.loc
  ofName := I.ofName
  ofName_smul := I.ofName_smul

theorem ModelD16.flat_structured (I : ModelD16 𝔸 S W) : I.structured.flat = I := rfl

theorem Structured.Model.structured_flat (I : Structured.Model 𝔸 S W) : I.flat.structured = I := rfl

/-- Supply the machine and its choice law once, then use the existing judgments. -/
abbrev ModelD16.ofInterpretation (J : Interpretation 𝔸 S W)
    (M : Machine 𝔸 (actSigOf S J.base) W) (f : S.Flip)
    (h : ∀ (a : TyDen J.base (S.esrc f.op)) (w : W),
      M.step ⟨f.op, a⟩ w =
        some {o | o = Res.mk ∅ (f.inl J.base, w) ∨ o = Res.mk ∅ (f.inr J.base, w)}) :
    ModelD16 𝔸 S W :=
  (Structured.Model.mk J M f h).flat

end Ref

end SSA
