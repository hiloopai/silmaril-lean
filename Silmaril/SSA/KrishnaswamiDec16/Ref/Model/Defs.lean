module

public import Silmaril.SSA.Krishnaswami.Ref.Model.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Model.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom

/-- A designated action `flip : 1 → 1 + 1` of a signature: the action of choice
(notes/concurrent/ghost.md, "The operations").  The calculus with threads is over a signature
with a choice: `r ⊕ r'`, `≲` and the rule `det` name it. -/
structure Sig.Flip (S : Sig) where
  /-- the action -/
  op : S.EOp
  /-- its argument is of type `1` -/
  src : S.esrc op = .unit
  /-- its result is of type `1 + 1` -/
  trg : S.etrg op = .sum .unit .unit

namespace Sig.Flip

open Ref

variable {S : Sig} (F : S.Flip) (base : S.Base → Type)

/-- The argument of `flip`, in a model. -/
def arg : TyDen base (S.esrc F.op) :=
  cast (congrArg (TyDen base) F.src.symm) PUnit.unit

/-- The result `ιl ()` of `flip`, in a model. -/
def inl : TyDen base (S.etrg F.op) :=
  cast (congrArg (TyDen base) F.trg.symm) (Sum.inl PUnit.unit)

/-- The result `ιr ()` of `flip`, in a model. -/
def inr : TyDen base (S.etrg F.op) :=
  cast (congrArg (TyDen base) F.trg.symm) (Sum.inr PUnit.unit)

end Sig.Flip

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] {B : Type}

/-- An element of a type that is `1` is the element. -/
theorem TyDen.eq_of_unit {base : B → Type} {A : Ty B} (h : A = .unit) (a : TyDen base A) :
    a = cast (congrArg (TyDen base) h.symm) PUnit.unit := by
  subst h
  rfl

/-- The two injections of a type that is `1 + 1` differ. -/
theorem TyDen.inl_ne_inr {base : B → Type} {A : Ty B} (h : A = .sum .unit .unit) :
    cast (congrArg (TyDen base) h.symm) (Sum.inl PUnit.unit) ≠
      cast (congrArg (TyDen base) h.symm) (Sum.inr PUnit.unit) := by
  subst h
  intro e
  cases e

/-- An element of a type that is `1` has no name. -/
theorem TyDen.smul_of_unit {base : B → Type} [∀ b, Nominal 𝔸 (base b)] {A : Ty B}
    (h : A = .unit) (π : FinPerm 𝔸) (a : TyDen base A) : π • a = a := by
  subst h
  rfl

/-- An element of a type that is `1 + 1` has no name. -/
theorem TyDen.smul_of_bool {base : B → Type} [∀ b, Nominal 𝔸 (base b)] {A : Ty B}
    (h : A = .sum .unit .unit) (π : FinPerm 𝔸) (b : TyDen base A) : π • b = b := by
  subst h
  rcases b with u | u <;> rfl

end Ref

open Ref in
/-- A model of a signature (note 5.1), without its requirements (I0)–(I8), which are
separate properties. -/
structure Ref.ModelD16 (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (S : Sig) (W : Type)
    [NomSepAlg 𝔸 W] where
  /-- the set of each base type -/
  base : S.Base → Type
  [nom : ∀ b, Nominal 𝔸 (base b)]
  /-- the meaning of each pure instruction -/
  pop : (p : S.POp) → TyDen base (S.psrc p) → TyDen base (S.ptrg p)
  /-- it is equivariant -/
  pop_smul : ∀ (p : S.POp) (π : FinPerm 𝔸) (a : TyDen base (S.psrc p)), pop p (π • a) = π • pop p a
  /-- the step of each action -/
  mach : Machine 𝔸 (actSigOf S base) W
  /-- the designated action `flip : 1 → 1 + 1` (notes/concurrent/ghost.md, "The operations") -/
  flip : S.Flip
  /-- the step of `flip`: either injection, the state as it was, no name -/
  flip_step : ∀ (a : TyDen base (S.esrc flip.op)) (w : W),
    mach.step ⟨flip.op, a⟩ w =
      some {o | o = Res.mk ∅ (flip.inl base, w) ∨ o = Res.mk ∅ (flip.inr base, w)}
  /-- the base type `Loc` -/
  loc : S.Base
  /-- a name as an element of `⟦Loc⟧` -/
  ofName : 𝔸 → base loc
  ofName_smul : ∀ (π : FinPerm 𝔸) (l : 𝔸), ofName (π l) = π • ofName l

namespace Ref.ModelD16

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  (I : ModelD16 𝔸 S W)

instance (b : S.Base) : Nominal 𝔸 (I.base b) := I.nom b

/-- `⟦A⟧` -/
abbrev ty (A : S.Ty) : Type := TyDen I.base A

/-- `⟦Γ⟧` -/
abbrev env (Γ : Ctx S) : Type := EnvDen I.base Γ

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

/-- The value of a variable in an environment. -/
def var : {Γ : Ctx S} → {A : S.Ty} → Var Γ A → I.env Γ → I.ty A
  | _ :: _, _, .z, γ => γ.2
  | _ :: _, _, .s x, γ => var x γ.1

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

/-- The actions of the model and the ghost operations. -/
abbrev sig : ActSig.{0} := ghostSig 𝔸 (actSigOf S I.base) (TyDen I.base) W

/-- The machine of the model, with the ghost steps. -/
noncomputable abbrev M : Machine 𝔸 I.sig W := I.mach.withGhost (TyDen I.base)

/-- The trees of the model. -/
abbrev T (X : Type) : Type := Tree I.sig.R X

/-- The scheduler, in the machine with the ghost steps. -/
abbrev sch : I.M.Sched := I.sched.ghost (TyDen I.base)

end Ref.ModelD16

end SSA
