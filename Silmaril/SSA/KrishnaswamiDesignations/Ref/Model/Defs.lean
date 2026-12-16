module

public import Silmaril.SSA.KrishnaswamiBridge.Ref.Model.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.Des.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Model.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

open Ref in
/-- **The interpretation of a signature** (plan decision 58): the types and the values, with no
machine.  The states `W`, the algebra of parts, are a parameter: no field names them, and the
trees and the assertions of an interpretation are over them. -/
structure Ref.Interpretation (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} (𝒟 : S.BaseDes)
    (W : Type) [NomSepAlg 𝔸 W] where
  /-- the set of each base type -/
  base : S.Base → Type
  [nom : ∀ b, Nominal 𝔸 (base b)]
  /-- the meaning of each pure instruction -/
  pop : (p : S.POp) → TyDen base (S.psrc p) → TyDen base (S.ptrg p)
  /-- it is equivariant -/
  pop_smul : ∀ (p : S.POp) (π : FinPerm 𝔸) (a : TyDen base (S.psrc p)), pop p (π • a) = π • pop p a
  /-- a name as an element of `⟦Loc⟧` -/
  ofName : 𝔸 → base 𝒟.loc
  ofName_smul : ∀ (π : FinPerm 𝔸) (l : 𝔸), ofName (π l) = π • ofName l
  /-- the families that an `observe` may read (plan decision 68; notes/concurrent/syntax.md 3.8).
  By default every family: the states are what the machine has. -/
  Observable : (A : S.Ty) → Fam 𝔸 (TyDen base A) W → Prop := fun _ _ => True

open Ref in
/-- A model of a signature (note 5.1), without its requirements (I0)–(I8), which are
separate properties: an interpretation, and a machine for its actions. -/
structure Ref.Model (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} (𝒟 : S.BaseDes) (W : Type)
    [NomSepAlg 𝔸 W] extends Ref.Interpretation 𝔸 𝒟 W where
  /-- the step of each action -/
  mach : Machine 𝔸 (actSigOf S base) W
  /-- the step of `flip`: either injection, the state as it was, no name -/
  flip_step : ∀ (a : TyDen base (S.esrc 𝒟.flip.op)) (w : W),
    mach.step ⟨𝒟.flip.op, a⟩ w =
      some {o | o = Res.mk ∅ (𝒟.flip.inl base, w) ∨ o = Res.mk ∅ (𝒟.flip.inr base, w)}

instance Ref.Interpretation.instNominalBase {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig}
    {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W] (J : Ref.Interpretation 𝔸 𝒟 W) (b : S.Base) :
    Nominal 𝔸 (J.base b) := J.nom b

/-- The base type `Loc` of an interpretation: that of its designation. -/
abbrev Ref.Interpretation.loc {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes}
    {W : Type} [NomSepAlg 𝔸 W] (_J : Ref.Interpretation 𝔸 𝒟 W) : S.Base := 𝒟.loc

/-- The designated action `flip : 1 → 1 + 1` of an interpretation: that of its designation
(notes/concurrent/ghost.md, "The operations"). -/
abbrev Ref.Interpretation.flip {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes}
    {W : Type} [NomSepAlg 𝔸 W] (_J : Ref.Interpretation 𝔸 𝒟 W) : S.Flip := 𝒟.flip

namespace Ref.Interpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type}
  [NomSepAlg 𝔸 W] (I : Interpretation 𝔸 𝒟 W)

/-- `⟦A⟧` -/
abbrev ty (A : S.Ty) : Type := TyDen I.base A

/-- `⟦Γ⟧` -/
abbrev env (Γ : Ctx S) : Type := EnvDen I.base Γ

/-- The value of a variable in an environment. -/
def var : {Γ : Ctx S} → {A : S.Ty} → Var Γ A → I.env Γ → I.ty A
  | _ :: _, _, .z, γ => γ.2
  | _ :: _, _, .s x, γ => var x γ.1

theorem var_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {A : S.Ty} → (x : Var Γ A) → (γ : I.env Γ) →
    I.var x (π • γ) = π • I.var x γ
  | _ :: _, _, .z, _ => rfl
  | _ :: _, _, .s x, γ => var_smul π x γ.1

/-- `⟦v⟧_γ` -/
def val : {Γ : Ctx S} → {A : S.Ty} → Tm S .pure Γ A → I.env Γ → I.ty A
  | _, _, .var x, γ => I.var x γ
  | _, _, .pop p v, γ => I.pop p (val v γ)
  | _, _, .let_ v w, γ => val w (γ, val v γ)
  | _, _, .unit, _ => PUnit.unit
  | _, _, .pair v w, γ => (val v γ, val w γ)
  | _, _, .letpair v w, γ => val w ((γ, (val v γ).1), (val v γ).2)
  | _, _, .inl v, γ => Sum.inl (val v γ)
  | _, _, .inr v, γ => Sum.inr (val v γ)
  | _, _, .case v w₁ w₂, γ =>
      match val v γ with
      | .inl a => val w₁ (γ, a)
      | .inr b => val w₂ (γ, b)
  | _, _, .abort v, γ => (val v γ).elim

/-- The actions of the interpretation and the ghost operations. -/
abbrev sig : ActSig.{0} := ghostSig 𝔸 (actSigOf S I.base) (TyDen I.base) W

/-- The trees of the interpretation. -/
abbrev T (X : Type) : Type := Tree I.sig.R X

end Ref.Interpretation

namespace Ref.Model

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type}
  [NomSepAlg 𝔸 W] (I : Model 𝔸 𝒟 W)

/-- The scheduler of the model (lab-assertions-par.md 10.1): its choice is the action `flip`. -/
def sched : I.mach.Sched where
  ch := ⟨I.flip.op, I.flip.arg I.base⟩
  l := I.flip.inl I.base
  r := I.flip.inr I.base
  ne := TyDen.inl_ne_inr I.flip.trg
  fix_ch := fun π => by
    show (⟨I.flip.op, π • I.flip.arg I.base⟩ : (actSigOf S I.base).Act) = _
    rw [TyDen.smul_of_unit I.flip.src]
  fix_res := fun π b => TyDen.smul_of_bool I.flip.trg π b
  step_eq := fun w => I.flip_step _ w

/-- The machine of the model, with the ghost steps. -/
noncomputable abbrev M : Machine 𝔸 I.sig W := I.mach.withGhost (TyDen I.base)

/-- The scheduler, in the machine with the ghost steps. -/
abbrev sch : I.M.Sched := I.sched.ghost (TyDen I.base)

end Ref.Model

end SSA.Designated
