module

public import Silmaril.SSA.Krishnaswami.Cat.LogPred.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Eqv.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Sem.Thms

/-!
# Pure EEC† in a model without iteration

Adapted from Neel Krishnaswami, *SSA v2*, `lean/SSA/EEC/{Sem,Purity}.lean`
and `notes/proofs.md` §8.12. See [the source and theorem guide](README.md).
Use the original typed syntax, types, copowers and logical predicate.
Only the pure instructions need interpretations.
-/

@[expose] public section

namespace Silmaril.SSA.ModelPurity

open _root_.SSA EEC CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe v u

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

structure PureInterp (S : Sig) (N : Model V) where
  base : S.Base → V
  pop (p : S.POp) : vty N base (ofTy (S.psrc p)) ⟶ vty N base (ofTy (S.ptrg p))

/-- Forget iteration and the two effectful interpretations. -/
abbrev restrict {S : Sig} {M : ElgotModel V} (I : EEC.Interp S M) : PureInterp S M.toModel :=
  ⟨I.base, I.pop⟩

namespace PureInterp

variable {S : Sig} {N : Model V} (I : PureInterp S N)

abbrev vt (A : VTy S.Base) := vty N I.base A
abbrev ct (P : CTy S.Base) := cty N I.base P
abbrev ret (R : RTy S.Base) := retCopow N I.base R
abbrev lab (L : LTy S.Base) := labCopow N I.base L

@[reducible] def ctx : EEC.Ctx S → V
  | [] => 𝟙_ V
  | A :: Γ => ctx Γ ⊗ I.vt A

@[reducible] def stp : EEC.Stoup S → N.Obj
  | none => N.I
  | some P => I.ct P

def var : {Γ : EEC.Ctx S} → {A : VTy S.Base} → EEC.Var Γ A → (I.ctx Γ ⟶ I.vt A)
  | _ :: Γ, _, .z => snd (I.ctx Γ) _
  | B :: Γ, _, .s x => fst (I.ctx Γ) (I.vt B) ≫ var x

theorem left {a b : Bool} (h : (a && b) = true) : a = true :=
  ((Bool.and_eq_true a b).mp h).1

theorem right {a b : Bool} (h : (a && b) = true) : b = true :=
  ((Bool.and_eq_true a b).mp h).2

mutual
/-- Interpret a pure value, including linear abstraction over a pure computation. -/
def val : {Γ : EEC.Ctx S} → {A : VTy S.Base} → (t : Val S Γ A) →
    t.isPure = true → (I.ctx Γ ⟶ I.vt A)
  | _, _, .var x, _ => I.var x
  | _, _, .unit, _ => toUnit _
  | _, _, .pair t s, h => lift (val t (left h)) (val s (right h))
  | _, _, .pop p t, h => val t h ≫ I.pop p
  | _, _, .inl t, h => val t h ≫ Distributive.inl _ _
  | _, _, .inr t, h => val t h ≫ Distributive.inr _ _
  | _, _, .llam t, h => cmp t h
  | _, _, .let_ t s, h => lift (𝟙 _) (val t (left h)) ≫ val s (right h)
  | _, _, .letpair t s, h =>
    lift (𝟙 _) (val t (left h)) ≫ _root_.SSA.Interp.unpair _ _ _ ≫ val s (right h)
  | _, _, .case t s u, h =>
    lift (𝟙 _) (val t (left (left h))) ≫ Distributive.case (val s (right (left h))) (val u (right h))
  | _, _, .abort t, h => lift (𝟙 _) (val t h) ≫ Distributive.abort

/-- Interpret pure computations even at intermediate types outside either fragment. -/
def cmp : {Γ : EEC.Ctx S} → {Δ : Stoup S} → {P : CTy S.Base} → (t : Cmp S Γ Δ P) →
    t.isPure = true → (I.ctx Γ ⟶ N.hom (I.stp Δ) (I.ct P))
  | _, _, _, .let_ t s, h => lift (𝟙 _) (val t (left h)) ≫ cmp s (right h)
  | _, _, _, .letpair t s, h =>
    lift (𝟙 _) (val t (left h)) ≫ _root_.SSA.Interp.unpair _ _ _ ≫ cmp s (right h)
  | _, _, _, .case t s u, h =>
    lift (𝟙 _) (val t (left (left h))) ≫ Distributive.case (cmp s (right (left h))) (cmp u (right h))
  | _, _, _, .abort t, h => lift (𝟙 _) (val t h) ≫ Distributive.abort
  | _, _, _, .stoup, _ => toUnit _ ≫ N.id _
  | _, _, _, .slet t s, h => N.comp (cmp t (left h)) (cmp s (right h))
  | _, _, _, .star, _ => toUnit _ ≫ N.id _
  | _, _, _, .letstar t s, h => N.comp (cmp t (left h)) (cmp s (right h))
  | _, _, _, .tens t s, h => N.comp (cmp s (right h)) (val t (left h) ≫ N.inn _ _)
  | _, _, _, .lettens t s, h => N.comp (cmp t (left h)) (N.cocur (cmp s (right h)))
  | _, _, _, .lam t, h => N.cur (cmp t h)
  | _, _, _, .app t s, h => N.comp (cmp t (left h)) (val s (right h) ≫ N.ev _ _)
  | _, _, _, .pair t s, h => N.pair (cmp t (left h)) (cmp s (right h))
  | _, _, _, .fst t, h => N.comp (cmp t h) (toUnit _ ≫ N.pfst _ _)
  | _, _, _, .snd t, h => N.comp (cmp t h) (toUnit _ ≫ N.psnd _ _)
  | _, _, _, .top, _ => toUnit _ ≫ N.bang _
  | _, _, _, .inl t, h => N.comp (cmp t h) (toUnit _ ≫ N.cinl _ _)
  | _, _, _, .inr t, h => N.comp (cmp t h) (toUnit _ ≫ N.cinr _ _)
  | _, _, _, .match_ t s u, h =>
    N.comp (cmp t (left (left h))) (N.copair (cmp s (right (left h))) (cmp u (right h)))
  | _, _, _, .absurd t, h => N.comp (cmp t h) (toUnit _ ≫ N.init _)
  | _, _, _, .lapp .., h => Bool.noConfusion h
  | _, _, _, .opd .., h => Bool.noConfusion h
  | _, _, _, .opl .., h => Bool.noConfusion h
  | _, _, _, .iter .., h => Bool.noConfusion h
  | _, _, _, .fix .., h => Bool.noConfusion h
end

/-- The code of a computation type in the model.  Nothing is said about `R` and `⊤`. -/
def codeD : (P : CTy S.Base) → Model.Code N (I.ct P)
  | .ans => .triv _
  | .one => .one
  | .tensor A P => .tensor (I.vt A) (codeD P)
  | .arr A P => .arr (I.vt A) (codeD P)
  | .with_ P Q => .with_ (codeD P) (codeD Q)
  | .top => .triv _
  | .oplus P Q => .oplus (codeD P) (codeD Q)
  | .empty => .empty

/-- The code of a stoup in the model: the empty stoup is `I`. -/
def stpCodeD : (Δ : Stoup S) → Model.Code N (I.stp Δ)
  | none => .one
  | some P => I.codeD P

/-! ## The label side -/

/-- The code of a computation type in the dual model, where `R` is the unit, `A ⇒ P` is a
copower, `P & Q` is a coproduct and `⊤` is the initial object.  Nothing is said about `I` and
`∅`. -/
def codeL : (P : CTy S.Base) → Model.Code N.dual (I.ct P)
  | .ans => .one
  | .one => .triv _
  | .tensor A P => .arr (I.vt A) (codeL P)
  | .arr A P => .tensor (I.vt A) (codeL P)
  | .with_ P Q => .oplus (codeL P) (codeL Q)
  | .top => .empty
  | .oplus P Q => .with_ (codeL P) (codeL Q)
  | .empty => .triv _

/-- The code of a stoup in the dual model: nothing is said about the empty stoup. -/
def stpCodeL : (Δ : Stoup S) → Model.Code N.dual (I.stp Δ)
  | none => .triv _
  | some P => I.codeL P

end PureInterp

end Silmaril.SSA.ModelPurity
