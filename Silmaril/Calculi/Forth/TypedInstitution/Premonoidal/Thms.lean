module

public import Silmaril.Calculi.Forth.TypedInstitution.Premonoidal.Defs

/-! At a coherent prefix model the categorical and ordinary monadic folds
give exactly the same institutions, for arbitrary observations of arrows. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution.Categorical

open Typed CategoryTheory Premonoidal.Concrete

variable {T : Type} {X : Signature T} {m : Type → Type} [Monad m] [LawfulMonad m]
variable (test : X.alphabet.Atom → Bool) (h : Prefix X.spec m)
variable (ok : Coherent (X := X) test (handler h))

include ok in
theorem independent : Independent (X := X) (model test h) := by
  intro _ _ _ p q; apply Kleisli.hom_ext; apply ConcreteCategory.coe_ext; funext x
  exact (agreement test h p x).trans ((congrFun (ok p q) x).trans (agreement test h q x).symm)

noncomputable def prefixModel : Interpretation X (K m) :=
  interpretation (model test h) (independent test h ok)

variable {i o : Shape T} (a : Arrow .finite X i o)

/-- Compare the two different Kleisli presentations by evaluating their arrows. -/
theorem agrees (x : Stack X.spec i) :
    ((prefixModel test h ok).eval a).of x = (monadic test (handler h) ok).eval a x :=
  agreement test h a.expansion x

/-- Program framing is interpreted by whiskering with the untouched suffix. -/
theorem framed (s : Shape T) :
    (prefixModel test h ok).eval (a.frame s) =
      ((stackLayout X.spec).lift (J m)).frame s ((prefixModel test h ok).eval a) :=
  ((prefixModel test h ok).eval_eq_fold (a.frame s) (a.expansion.frame s)).trans (frame_agreement test h a.expansion s)

/-- A family of targets for the same ordinary lawful monad. -/
structure Target (T : Type) (m : Type → Type) [Monad m] [LawfulMonad m] where
  sig : Signature T
  test : sig.alphabet.Atom → Bool
  ops : Prefix sig.spec m
  coherent : Coherent (X := sig) test (handler ops)

namespace Target
noncomputable def eval (d : Model X (sig (T := T) (m := m))) (p : Arrow .finite X i o) :
    ((stackLayout d.target.sig.spec).lift (J m)).Arrow i o :=
  (prefixModel d.target.test d.target.ops d.target.coherent).eval (p.map d.names)

theorem eval_frame (d : Model X (sig (T := T) (m := m))) (p : Arrow .finite X i o) (s : Shape T) :
    eval d (p.frame s) = ((stackLayout d.target.sig.spec).lift (J m)).frame s (eval d p) :=
  framed d.target.test d.target.ops d.target.coherent (p.map d.names) s

variable {R : Target T m → Shape T → Shape T → Type*}
variable (view : ∀ d i o, (Stack d.sig.spec i → m (Stack d.sig.spec o)) → Set (R d i o))

noncomputable def ordinary : Observation .finite (sig (T := T) (m := m)) :=
  Observation.ofFunctor (fun d => (monadic d.test (handler d.ops) d.coherent).semantics) R view

noncomputable def categorical : Observation .finite (sig (T := T) (m := m)) :=
  Observation.ofFunctor (fun d => (prefixModel d.test d.ops d.coherent).semantics) R
    (fun d i o f => view d i o (fun x => f.of x))

theorem behavior_eq (d : Model X (sig (T := T) (m := m))) (p : Arrow .finite X i o) :
    d.behavior (categorical view) p = d.behavior (ordinary view) p :=
  congrArg (view d.target i o) (funext (agrees d.target.test d.target.ops d.target.coherent (p.map d.names)))

theorem sat_iff (d : Model X (sig (T := T) (m := m))) (s : Sentence .finite X) :
    d.Sat (categorical view) s ↔ d.Sat (ordinary view) s := by
  rcases s with ⟨_, _, a | a⟩ <;>
    simp only [Model.Sat, Silmaril.Logic.Institution.Observational.Sentence.Holds, behavior_eq] <;> rfl

noncomputable def comparisonIso : (categorical view).rooms ≅ (ordinary view).rooms :=
  Observation.comparison _ _ (fun _ d => sat_iff view d)

end Target
end Silmaril.Calculi.Forth.TypedInstitution.Categorical
