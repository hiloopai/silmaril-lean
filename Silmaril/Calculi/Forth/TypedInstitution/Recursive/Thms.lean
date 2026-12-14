module

public import Silmaril.Calculi.Forth.TypedInstitution.Recursive.Defs

/-! Any common view of the closed premonoidal arrow and the handled
Forth computation gives naturally isomorphic institutions. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution.Recursive

open CategoryTheory Elgot
open Typed (Shape Stack)

universe v
variable {T : Type} {m : Type → Type} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
  (d : Recursive T m) {i o : Shape T}

abbrev Action (i : Shape T) := Stack d.sig.spec i → d.World → m (Effects.Reply d.sig.alphabet.Atom d.World)

def lower (f : d.layout.Arrow i o) : d.Action i :=
  fun x => Typed.Open.lower (f.of x)

def handled (a : Arrow .general d.sig i o) : d.Action i :=
  fun x w => Denotation.code d.rules d.raw a.code ⟨x.val, w⟩

theorem agrees (a : Arrow .general d.sig i o) : d.lower (d.eval a) = d.handled a := by
  funext x w
  exact (bind_pure_comp Premonoidal.Recursive.reply _).trans
    (Premonoidal.Recursive.code_eq d.rules d.definitions d.realizes a.typing x w).symm

/-- The categorical model uses small stacks and computations. Its effects
can be mapped into larger universes before folding the open tree. -/
theorem fold_mapped {n : Type → Type v} [Monad n] [LawfulMonad n] [Iterate n] [LawfulElgotMonad n]
    (ψ : ForspElgot.IterHom m n) (a : Arrow .general d.sig i o) (x : Stack d.sig.spec i) (w : d.World) :
    ψ.map (d.lower (d.eval a) x w) =
      ITree.Interpret.fold (Denotation.eventHandler (fun p st => ψ.map (d.raw p st)))
        (Denotation.tree d.rules (.start a.code x.val w)) := by
  rw [agrees, handled, Denotation.map_code, Denotation.fold_tree]
  rfl

omit [Iterate m] [LawfulElgotMonad m] in
theorem lower_injective : Function.Injective (d.lower (i := i) (o := o)) := by
  intro f g h; apply Kleisli.hom_ext; apply ConcreteCategory.coe_ext; funext x
  exact OpenSystem.lower_injective (X := d.sig) (fun w => congrFun (congrFun h x) w)

variable {X : Signature T} (M : Model X (sig (T := T) (m := m)))

noncomputable def meaning (a : Arrow .general X i o) : M.target.layout.Arrow i o :=
  (M.semantics M.target.semantics).map a.hom

theorem meaning_frame (a : Arrow .general X i o) (s : Shape T) :
    meaning M (a.frame s) = M.target.layout.frame s (meaning M a) :=
  M.target.eval_frame (a.map M.names) s

variable {R : Recursive T m → Shape T → Shape T → Type*}
  (view : ∀ d i o, d.Action i → Set (R d i o))

noncomputable def categorical : Observation .general (sig (T := T) (m := m)) :=
  Observation.ofFunctor (C := fun d : Recursive T m => Premonoidal.Concrete.K (StateT d.World m))
    (fun d => d.semantics) R (fun d i o f => view d i o (d.lower (o := o) f))

def denotational : Observation .general (sig (T := T) (m := m)) :=
  ⟨R, fun d i o a => view d i o (d.handled a)⟩

theorem behavior_eq (a : Arrow .general X i o) :
    M.behavior (categorical view) a = M.behavior (denotational view) a :=
  congrArg (view M.target i o) (M.target.agrees (a.map M.names))

theorem sat_iff (s : Sentence .general X) :
    M.Sat (categorical view) s ↔ M.Sat (denotational view) s := by
  rcases s with ⟨_, _, a | a⟩ <;>
    simp only [Model.Sat, Silmaril.Logic.Institution.Observational.Sentence.Holds, behavior_eq] <;> rfl

noncomputable def comparisonIso : (categorical view).rooms ≅ (denotational view).rooms :=
  Observation.comparison _ _ (fun _ M => sat_iff M view)

/-- Retain the complete computation, before any possible-reply projection. -/
def full (i _o : Shape T) (f : d.Action i) : Set (d.Action i) := {f}

theorem full_eq_iff (a b : Arrow .general X i o) :
    M.Sat (categorical full) ⟨i, o, .eq a b⟩ ↔ meaning M a = meaning M b :=
  ⟨fun h => M.target.lower_injective (Set.singleton_injective h),
    fun h => congrArg (fun f => {M.target.lower f}) h⟩

theorem full_frame {a b : Arrow .general X i o}
    (h : M.Sat (categorical full) ⟨i, o, .eq a b⟩) (s : Shape T) :
    M.Sat (categorical full) ⟨_, _, .eq (a.frame s) (b.frame s)⟩ := by
  rw [full_eq_iff, meaning_frame, meaning_frame, (full_eq_iff M a b).mp h]

end Silmaril.Calculi.Forth.TypedInstitution.Recursive
