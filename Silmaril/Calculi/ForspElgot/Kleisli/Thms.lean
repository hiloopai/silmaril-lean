module

public import Silmaril.Calculi.ForspElgot.Kleisli.Defs
public import Silmaril.Calculi.ForspElgot.Relational.Thms
public import Silmaril.Calculi.ForspElgot.ITree.Thms

/-! # Changing effects and recovering the relational functor -/

public section
namespace Silmaril.Calculi.ForspElgot.Interpretation

open CategoryTheory Forsp Elgot
open ForspCategory (Program)

universe u v

variable {A : Carriers} [DecidableEq A.S] [EnvOps A.S A.Value A.E] [StackOps A.Value A.K]
variable {m : Type → Type u} {n : Type → Type v}
variable [Monad m] [LawfulMonad m] [Iterate m] [Monad n] [LawfulMonad n] [Iterate n]
variable (I : Interpretation A m) (φ : IterHom m n)

theorem map_arrow (f : Program I.rules.quote A.D A.P) :
    φ.kleisli.map (I.arrow f) = (I.map φ).arrow f := by
  funext r
  cases r with
  | ok st => exact map_denoteConfig I.rules I.handler φ ⟨.code f.body, st, []⟩
  | error e => exact φ.map_pure (Except.error e : Outcome A.S A.E A.K A.W)

/-- Changing primitive handlers by an iteration morphism is postcomposition
by its induced Kleisli functor. -/
theorem map_semantics [LawfulElgotMonad m] [LawfulElgotMonad n] :
    I.semantics ⋙ φ.kleisli = (I.map φ).semantics :=
  Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (I.map_arrow φ f))

variable {S D P W : Type} [DecidableEq S] (rules : Rules S W) (spec : PrimSpec S D P W)

/-- Membership in the powerset arrow gives exactly the graph of the
operational relational functor, including on exceptional inputs. -/
theorem relational_arrow (f : Program rules.quote D P) (s r : ForspTyped.Partial.Outcome S D P W) :
    r ∈ SetM.run (α := ForspTyped.Partial.Outcome S D P W)
      ((Interpretation.mk (A := Carriers.lists S D P W) rules (relational spec)).arrow f s) ↔
      (s, r) ∈ ((ForspCategory.semantics rules spec).map f.arrow).rel := by
  cases s with
  | ok st => exact mem_code rules spec f.body st r
  | error e => exact Nondet.mem_pure_iff

/-- Every list-backed interpretation factors through the open tree functor. -/
theorem fold_semantics [LawfulElgotMonad m] (h : HandlerM m S D P (Env S D P) (Stack S D P) W) :
    (openTree (D := D) (P := P) rules).semantics ⋙ (foldHom h).kleisli =
      (Interpretation.mk (A := Carriers.lists S D P W) rules h).semantics := by
  rw [map_semantics (openTree (D := D) (P := P) rules) (foldHom h)]
  exact congrArg (β := ForspCategory.Programs rules.quote D P ⥤ KleisliCat m)
    (fun k => (Interpretation.mk (A := Carriers.lists S D P W) rules k).semantics)
    (fold_request h)

end Silmaril.Calculi.ForspElgot.Interpretation
