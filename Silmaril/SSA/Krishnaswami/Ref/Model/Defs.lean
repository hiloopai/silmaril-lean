module

public import Silmaril.SSA.Krishnaswami.Ghost.Triples.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Syntax.Thms
public import Silmaril.SSA.Krishnaswami.Par.Nest.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Model.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# λ_lab with assertions: models (lab-assertions.md 5.1, 5.5)

* `TyDen base A`, `EnvDen base Γ`: the nominal sets denoted by a type and by a context, given
  nominal sets for the base types.
* `Model 𝔸 S W`: nominal sets for the base types, equivariant pure instructions, a step for
  each action, and a scheduler: one action is its choice (lab-assertions-par.md 10.1).  The
  states `W` are a nominal separation algebra.
* `Model.val`: the denotation of a value, `⟦v⟧_γ`; it is equivariant (`val_smul`).
* `Model.M`: the machine of the model with the ghost steps; `Model.T X`: its trees.

Everything is in `Type`.  A sort is a type of the signature: a signature that wants a sort
that is not a data type has it as a base type.
-/

@[expose] public section

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {B : Type}

/-- The set denoted by a type. -/
@[reducible]
def TyDen (base : B → Type) : Ty B → Type
  | .base X => base X
  | .unit => PUnit
  | .prod A A' => TyDen base A × TyDen base A'
  | .zero => PEmpty
  | .sum A A' => TyDen base A ⊕ TyDen base A'

/-- The set denoted by a context: its environments.  The newest variable is last. -/
@[reducible]
def EnvDen (base : B → Type) : List (Ty B) → Type
  | [] => PUnit
  | A :: Γ => EnvDen base Γ × TyDen base A

variable (𝔸) in
/-- The denotation of a type is a nominal set. -/
@[reducible]
def TyDen.nominal (base : B → Type) [∀ b, Nominal 𝔸 (base b)] : (A : Ty B) → Nominal 𝔸 (TyDen base A)
  | .base X => inferInstanceAs (Nominal 𝔸 (base X))
  | .unit => Nominal.discrete 𝔸 PUnit
  | .prod A A' =>
      letI := TyDen.nominal base A
      letI := TyDen.nominal base A'
      inferInstanceAs (Nominal 𝔸 (TyDen base A × TyDen base A'))
  | .zero => Nominal.discrete 𝔸 PEmpty
  | .sum A A' =>
      letI := TyDen.nominal base A
      letI := TyDen.nominal base A'
      inferInstanceAs (Nominal 𝔸 (TyDen base A ⊕ TyDen base A'))

instance (base : B → Type) [∀ b, Nominal 𝔸 (base b)] (A : Ty B) : Nominal 𝔸 (TyDen base A) :=
  TyDen.nominal 𝔸 base A

variable (𝔸) in
/-- The environments of a context are a nominal set. -/
@[reducible]
def EnvDen.nominal (base : B → Type) [∀ b, Nominal 𝔸 (base b)] :
    (Γ : List (Ty B)) → Nominal 𝔸 (EnvDen base Γ)
  | [] => Nominal.discrete 𝔸 PUnit
  | A :: Γ =>
      letI := EnvDen.nominal base Γ
      inferInstanceAs (Nominal 𝔸 (EnvDen base Γ × TyDen base A))

instance (base : B → Type) [∀ b, Nominal 𝔸 (base b)] (Γ : List (Ty B)) :
    Nominal 𝔸 (EnvDen base Γ) :=
  EnvDen.nominal 𝔸 base Γ

/-- The actions of a signature, with their arguments and results in the model. -/
def actSigOf (S : Sig) (base : S.Base → Type) : ActSig.{0} where
  Kind := S.EOp
  Arg f := TyDen base (S.esrc f)
  Ret f := TyDen base (S.etrg f)

instance (S : Sig) (base : S.Base → Type) [∀ b, Nominal 𝔸 (base b)] (k : (actSigOf S base).Kind) :
    Nominal 𝔸 ((actSigOf S base).Arg k) :=
  TyDen.nominal 𝔸 base (S.esrc k)

instance (S : Sig) (base : S.Base → Type) [∀ b, Nominal 𝔸 (base b)] (k : (actSigOf S base).Kind) :
    Nominal 𝔸 ((actSigOf S base).Ret k) :=
  TyDen.nominal 𝔸 base (S.etrg k)

end Ref

open Ref in
/-- A model of a signature (note 5.1), without its requirements (I0)–(I8), which are
separate properties. -/
structure Ref.Model (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (S : Sig) (W : Type)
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
  /-- the scheduler: one action is its choice (lab-assertions-par.md 10.1) -/
  sched : mach.Sched
  /-- the base type `Loc` -/
  loc : S.Base
  /-- a name as an element of `⟦Loc⟧` -/
  ofName : 𝔸 → base loc
  ofName_smul : ∀ (π : FinPerm 𝔸) (l : 𝔸), ofName (π l) = π • ofName l

namespace Ref.Model

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  (I : Model 𝔸 S W)

instance (b : S.Base) : Nominal 𝔸 (I.base b) := I.nom b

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

/-- The actions of the model and the ghost operations. -/
abbrev sig : ActSig.{0} := ghostSig 𝔸 (actSigOf S I.base) (TyDen I.base) W

/-- The machine of the model, with the ghost steps. -/
noncomputable abbrev M : Machine 𝔸 I.sig W := I.mach.withGhost (TyDen I.base)

/-- The trees of the model. -/
abbrev T (X : Type) : Type := Tree I.sig.R X

/-- The scheduler, in the machine with the ghost steps. -/
abbrev sch : I.M.Sched := I.sched.ghost (TyDen I.base)

end Ref.Model

end SSA
