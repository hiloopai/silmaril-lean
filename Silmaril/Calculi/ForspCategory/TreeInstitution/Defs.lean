module

public import Silmaril.Calculi.ForspElgot.Kleisli.Thms
public import Silmaril.Calculi.ForspCategory.Institution.Thms
public import Silmaril.Semantics.ITree.Trace.Thms

/-! # Equations and trace inclusion before answering primitive requests -/

@[expose] public section
namespace Silmaril.Calculi.ForspCategory

open CategoryTheory Forsp ForspTyped Elgot Silmaril.Logic.Institution

/-- The weak request monad on small result types. -/
abbrev Open (S D P W : Type) : Type → Type 1 := ITree.Tree (ForspITree.Event S D P W)

theorem openTree_ok {S D P W : Type} [DecidableEq S] (rules : Rules S W)
    (f : Program rules.quote D P) (st : ListStore S D P W) :
    (ForspElgot.openTree rules).semantics.map f.arrow (.ok st) =
      ForspITree.denote rules (f.start st) :=
  ForspElgot.denoteConfig_request rules _

variable {A B : Signature}

namespace Model

universe u

abbrev carriers (M : Model A) := Forsp.Carriers.lists M.S M.D M.P M.W

abbrev Handler (M : Model A) (m : Type → Type u) := M.P → M.carriers.Store → m M.carriers.Reply

/-- Use this alphabet interpretation with a handler in any lawful Elgot monad. -/
def elgotFunctor (M : Model A) {m : Type → Type u} [Monad m] [LawfulMonad m] [Iterate m]
    [LawfulElgotMonad m] (h : M.Handler m) : A.programs ⥤ KleisliCat m :=
  renamingFunctor M.names ⋙ (ForspElgot.Interpretation.mk (A := M.carriers) M.rules h).semantics

/-- Realize the public names, leaving the primitive effects open. -/
noncomputable def openArrow (M : Model A) (f : A.Code) :
    Partial.Outcome M.S M.D M.P M.W → ForspITree.Tree M.S M.D M.P M.W :=
  (ForspElgot.openTree M.rules).semantics.map (rename M.names f).arrow

/-- Compare full weak trees on all inputs. The model's primitive relation
and projected calling convention enter only when observing these trees. -/
def openSat (M : Model A) : Sentence A → Prop
  | .eq f g => M.openArrow f = M.openArrow g
  | .le f g => ∀ x, ITree.TraceLE (M.openArrow f x) (M.openArrow g x)

theorem openArrow_reduct (σ : A ⟶ B) (M : Model B) (p : A.Code) :
    (M.reduct σ).openArrow p = M.openArrow (rename σ p) :=
  congrArg (fun (f : Program M.rules.quote M.D M.P) =>
    (ForspElgot.openTree M.rules).semantics.map f.arrow) (rename_comp σ M.names p)

theorem openSatisfaction (σ : A ⟶ B) (M : Model B) (ψ : Sentence A) :
    M.openSat (translate σ ψ) ↔ (M.reduct σ).openSat ψ := by
  cases ψ <;> simp only [translate, Observational.Sentence.map, openSat, openArrow_reduct] <;> rfl

end Model

/-- Keep the existing sentence and model functors, including their action
on every signature morphism. Only the satisfaction predicate changes. -/
def openClassic : ClassicInstitution.{1, 0, 0, 1, 1} Signature :=
  { ClassicInstitution.ofRoomFunctor rooms with
    Sat := fun _ M ψ => M.as.openSat ψ
    satisfaction := fun σ M ψ => Model.openSatisfaction σ M.as ψ }

def openInstitution : Inst.{1, 0, 0, 1, 1} where
  Sign := Signature
  I := openClassic.toRoomFunctor

end Silmaril.Calculi.ForspCategory
