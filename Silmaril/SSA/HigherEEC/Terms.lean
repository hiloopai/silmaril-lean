module

public import Silmaril.SSA.HigherEEC.Ports

/-!
# An intrinsically typed extension with explicit substitution

A context is a single value type. Extend it on the right for a binder.
A computation with stoup P and target Q is represented by its linear
abstraction. No operation treats the stoup as a cartesian variable.
-/

@[expose] public section

namespace Silmaril.SSA.HigherEEC

open _root_.SSA (Sig)
open _root_.SSA.EEC (Val Cmp ofTy)

/-- Instructions may have any higher-order value inputs and results.
Linear effects are passed as values of hom type. -/
abbrev Constants (S : Sig) := Value S.Base → Type

abbrev noConstants (S : Sig) : Constants S := fun _ => Empty

/-- Independent of the model. A source judgment can also be used whole. -/
inductive Term {S : Sig} (K : Constants S) : Value S.Base → Value S.Base → Type
  | value {Γ A} : Val S Γ A → Term K (context Γ) (ofValue A)
  | compute {Γ Δ P} : Cmp S Γ Δ P → Term K (context Γ) (.hom (stoup Δ) (ofComputation P))
  | const {X A} : K A → Term K X A
  | id {X} : Term K X X
  | comp {X Y Z} : Term K X Y → Term K Y Z → Term K X Z
  | unit {X} : Term K X .unit
  | pair {X A B} : Term K X A → Term K X B → Term K X (.prod A B)
  | fst {A B} : Term K (.prod A B) A
  | snd {A B} : Term K (.prod A B) B
  | inl {A B} : Term K A (.sum A B)
  | inr {A B} : Term K B (.sum A B)
  | abort {X Y} : Term K (.prod X .zero) Y
  | cases {X A B Y} :
      Term K (.prod X A) Y → Term K (.prod X B) Y → Term K (.prod X (.sum A B)) Y
  | lam {X A B} : Term K (.prod X A) B → Term K X (.fn A B)
  | unlam {X A B} : Term K X (.fn A B) → Term K (.prod X A) B
  | linId {X P} : Term K X (.hom P P)
  | seq {X P Q R} : Term K X (.hom P Q) → Term K X (.hom Q R) → Term K X (.hom P R)
  | cur {X A P Q} : Term K (.prod X A) (.hom P Q) → Term K X (.hom P (.pow A Q))
  | ev {A Q} : Term K A (.hom (.pow A Q) Q)
  | cocur {X A P Q} : Term K (.prod X A) (.hom P Q) → Term K X (.hom (.cop A P) Q)
  | inn {A P} : Term K A (.hom P (.cop A P))
  | pairC {X P Q R} : Term K X (.hom P Q) → Term K X (.hom P R) → Term K X (.hom P (.prod Q R))
  | fstC {X P Q} : Term K X (.hom (.prod P Q) P)
  | sndC {X P Q} : Term K X (.hom (.prod P Q) Q)
  | top {X P} : Term K X (.hom P .top)
  | casesC {X P Q R} : Term K X (.hom P R) → Term K X (.hom Q R) → Term K X (.hom (.sum P Q) R)
  | inlC {X P Q} : Term K X (.hom P (.sum P Q))
  | inrC {X P Q} : Term K X (.hom Q (.sum P Q))
  | empty {X Q} : Term K X (.hom .empty Q)
  | mapRet {X} (p q : Ports S.Base) :
      Term K (.prod X p.payload) q.payload → Term K X (.hom p.returns q.returns)
  | mapLab {X} (p q : Ports S.Base) :
      Term K (.prod X p.payload) q.payload → Term K X (.hom q.labels p.labels)
  | iter {X} (p q : Ports S.Base) :
      Term K X (.hom p.returns (.sum q.returns p.returns)) → Term K X (.hom p.returns q.returns)
  | fix {X} (p q : Ports S.Base) :
      Term K X (.hom (.prod p.labels q.labels) q.labels) → Term K X (.hom p.labels q.labels)

namespace Term

variable {S : Sig} {K : Constants S} {X Y A B : Value S.Base} {P Q : Computation S.Base}

def app (f : Term K X (.fn A B)) (v : Term K X A) : Term K X B :=
  (.pair .id v : Term K X _).comp f.unlam

/-- Lift a context substitution through one binder. -/
def extend (s : Term K X Y) (A : Value S.Base) : Term K (.prod X A) (.prod Y A) :=
  .pair (.comp .fst s) .snd

def toPower (f : Term K X (.fn A (.hom P Q))) : Term K X (.hom P (.pow A Q)) :=
  .cur f.unlam

def fromPower (f : Term K X (.hom P (.pow A Q))) : Term K X (.fn A (.hom P Q)) :=
  .lam (.seq (.comp .fst f) (.comp .snd .ev))

/-- Run a procedure, move to the second port, then exit on the next pass. -/
def twoStep (p q : Ports S.Base) (t : Term K X (.hom p.returns q.returns)) :
    Term K X (.hom (.branch p q : Ports _).returns q.returns) :=
  .iter (.branch p q) q (.casesC (.seq t (.seq .inrC .inrC)) .inlC)

/-- Two labels. The first uses the feedback label, which delegates to the external one. -/
def twoLabels (p q : Ports S.Base) (t : Term K X (.hom q.labels p.labels)) :
    Term K X (.hom q.labels (.branch p q : Ports _).labels) :=
  .fix q (.branch p q) (.pairC (.seq (.seq .sndC .sndC) t) .fstC)

end Term
end Silmaril.SSA.HigherEEC
