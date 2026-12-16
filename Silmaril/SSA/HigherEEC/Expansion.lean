module

public import Silmaril.SSA.HigherEEC.Terms

/-!
# Eliminating both primitive instruction forms from EEC†

Neel Krishnaswami proposes the label function type in
`notes/lambda-iter-and-eec.md` §7, item 5. Expand both native judgments
into explicit substitutions and applications of ordinary function values.
The target has no primitive pure or effectful instructions.
-/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Expansion

open _root_.SSA (Sig)
open _root_.SSA.EEC (Val Cmp Var VTy CTy RTy LTy ofTy)

/-- Retain only the base types of the signature. -/
abbrev bare (S : Sig) : Sig := ⟨S.Base, Empty, Empty, Empty.elim, Empty.elim, Empty.elim, Empty.elim⟩

/-- Each source operation becomes a closed value. The two effects can be independent. -/
inductive Symbol (S : Sig) : Value S.Base → Type
  | pure (f : S.POp) : Symbol S (.fn (ofValue (ofTy (S.psrc f))) (ofValue (ofTy (S.ptrg f))))
  | direct (f : S.EOp) :
      Symbol S (.fn (ofValue (ofTy (S.esrc f))) (.U (.F (ofValue (ofTy (S.etrg f))))))
  | label (f : S.EOp) :
      Symbol S (.fn (ofValue (ofTy (S.esrc f))) (.hom (.L (ofValue (ofTy (S.etrg f)))) .ans))

abbrev Code (S : Sig) := Term (S := bare S) (Symbol S)

variable {B : Type}

@[reducible] def retPorts : RTy B → Ports B
  | .ret a => .one (ofValue a)
  | .oplus p q => .branch (retPorts p) (retPorts q)
  | .empty => .none

@[reducible] def labPorts : LTy B → Ports B
  | .arr a => .one (ofValue a)
  | .with_ p q => .branch (labPorts p) (labPorts q)
  | .top => .none

theorem returns_eq : (p : RTy B) → (retPorts p).returns = ofComputation p.toC
  | .ret _ => rfl
  | .oplus p q => congrArg₂ Computation.sum (returns_eq p) (returns_eq q)
  | .empty => rfl

theorem labels_eq : (p : LTy B) → (labPorts p).labels = ofComputation p.toC
  | .arr _ => rfl
  | .with_ p q => congrArg₂ Computation.prod (labels_eq p) (labels_eq q)
  | .top => rfl

variable {S : Sig} {X Y Z : Value S.Base} {P Q : Computation S.Base}

def iterAt (p q : Ports S.Base) (hp : p.returns = P) (hq : q.returns = Q)
    (t : Code S X (.hom P (.sum Q P))) : Code S X (.hom P Q) := by
  subst P Q
  exact Term.iter (S := bare S) p q t

def fixAt (p q : Ports S.Base) (hp : p.labels = P) (hq : q.labels = Q)
    (t : Code S X (.hom (.prod P Q) Q)) : Code S X (.hom P Q) := by
  subst P Q
  exact Term.fix (S := bare S) p q t

def lookup : {Γ : _root_.SSA.EEC.Ctx S} → {A : VTy S.Base} → Var Γ A →
    Code S (context (S := S) Γ) (ofValue A)
  | _, _, .z => .snd
  | _, _, .s i => .comp .fst (lookup i)

def unpair : Code S (.prod X (.prod Y Z)) (.prod (.prod X Y) Z) :=
  .pair (.pair .fst (.comp .snd .fst)) (.comp .snd .snd)

mutual
/-- Expand a value structurally, without leaving any source judgments in the term. -/
def expandV : {Γ : _root_.SSA.EEC.Ctx S} → {A : VTy S.Base} → Val S Γ A →
    Code S (context (S := S) Γ) (ofValue A)
  | _, _, .var i => lookup i
  | _, _, .unit => .unit
  | _, _, .pair a b => .pair (expandV a) (expandV b)
  | _, _, .pop f a => .app (.const (.pure f)) (expandV a)
  | _, _, .inl a => .comp (expandV a) .inl
  | _, _, .inr b => .comp (expandV b) .inr
  | _, _, .llam t => expandC t
  | _, _, .let_ a b => .comp (.pair .id (expandV a)) (expandV b)
  | _, _, .letpair a b => .comp (.pair .id (expandV a)) (.comp unpair (expandV b))
  | _, _, .case a b c => .comp (.pair .id (expandV a)) (.cases (expandV b) (expandV c))
  | _, _, .abort a => .comp (.pair .id (expandV a)) .abort

/-- The stoup becomes the input of the linear map. An empty stoup uses the unit. -/
def expandC : {Γ : _root_.SSA.EEC.Ctx S} → {Δ : _root_.SSA.EEC.Stoup S} →
    {P : CTy S.Base} → Cmp S Γ Δ P → Code S (context (S := S) Γ) (.hom (stoup (S := S) Δ) (ofComputation P))
  | _, _, _, .let_ a t => .comp (.pair .id (expandV a)) (expandC t)
  | _, _, _, .letpair a t => .comp (.pair .id (expandV a)) (.comp unpair (expandC t))
  | _, _, _, .case a t u => .comp (.pair .id (expandV a)) (.cases (expandC t) (expandC u))
  | _, _, _, .abort a => .comp (.pair .id (expandV a)) .abort
  | _, _, _, .stoup => .linId
  | _, _, _, .lapp a t => .seq (expandC t) (expandV a)
  | _, _, _, .slet t u => .seq (expandC t) (expandC u)
  | _, _, _, .star => .linId
  | _, _, _, .letstar t u => .seq (expandC t) (expandC u)
  | _, _, _, .tens a t => .seq (expandC t) (.comp (expandV a) .inn)
  | _, _, _, .lettens t u => .seq (expandC t) (.cocur (expandC u))
  | _, _, _, .lam t => .cur (expandC t)
  | _, _, _, .app t a => .seq (expandC t) (.comp (expandV a) .ev)
  | _, _, _, .pair t u => .pairC (expandC t) (expandC u)
  | _, _, _, .fst t => .seq (expandC t) .fstC
  | _, _, _, .snd t => .seq (expandC t) .sndC
  | _, _, _, .top => .top
  | _, _, _, .inl t => .seq (expandC t) .inlC
  | _, _, _, .inr t => .seq (expandC t) .inrC
  | _, _, _, .match_ t u v => .seq (expandC t) (.casesC (expandC u) (expandC v))
  | _, _, _, .absurd t => .seq (expandC t) .empty
  | _, _, _, .opd f a => .app (.const (.direct f)) (expandV a)
  | _, _, _, .opl f a t => .seq (expandC t) (.app (.const (.label f)) (expandV a))
  | _, _, _, .iter (S₁ := p) (S₂ := q) s t =>
    .seq (expandC s) (iterAt (retPorts p) (retPorts q) (returns_eq p) (returns_eq q) (expandC t))
  | _, _, _, .fix (L := p) (M := q) s t =>
    .seq (expandC s) (fixAt (labPorts p) (labPorts q) (labels_eq p) (labels_eq q) (expandC t))
end

end Silmaril.SSA.HigherEEC.Expansion
