module

public import Silmaril.Calculi.ForspMetaTree.Thms
public import Silmaril.Calculi.ForspElgot.Kleisli.Thms

/-! # The program functor computed by the self-interpreter -/

@[expose] public section
namespace Silmaril.Calculi.ForspMetaTree
open CategoryTheory Elgot Forsp
open ForspCategory (Program Programs)
open ForspElgot (Interpretation openTree foldHom)
open ForspITree (Event)

universe v
variable {S D P W : Type} [DecidableEq S] (g : Rules S W)

/-- A successful input starts a fresh self-interpreter with the entire
guest store. An incoming fault bypasses the program. -/
noncomputable def arrow (p : Program g.quote D P) :
    Interpretation.carrier (Carriers.lists S D P W) (ITree.Tree (Event S D P W)) ⟶
      Interpretation.carrier (Carriers.lists S D P W) (ITree.Tree (Event S D P W)) :=
  ForspElgot.after (fun st => internal g ⟨.code p.body, st, []⟩)

theorem arrow_eq (p : Program g.quote D P) : arrow g p = (openTree g).arrow p := by
  unfold arrow Interpretation.arrow openTree
  simp only [internal_eq, ForspElgot.code_request]
  rfl

/-- Interpret a program by quoting it for the fixed Forsp host. -/
noncomputable def semantics : Programs g.quote D P ⥤ KleisliCat (ITree.Tree (Event S D P W)) :=
  Programs.interpret _ (arrow g)
    ((arrow_eq g .skip).trans (openTree (D := D) (P := P) g).arrow_skip)
    (fun f h => by
      rw [arrow_eq, arrow_eq, arrow_eq]
      exact (openTree g).arrow_seq f h)

theorem semantics_eq : semantics (D := D) (P := P) g = (openTree g).semantics :=
  Functor.hext (fun _ => rfl) (fun _ _ p => heq_of_eq (arrow_eq g p))

/-- Interpreting the remaining requests by any complete Elgot handler
recovers its direct program functor. -/
theorem fold_semantics {m : Type → Type v} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
    (h : GuestHandler m S D P W) :
    semantics g ⋙ (foldHom h).kleisli =
      (Interpretation.mk (A := Carriers.lists S D P W) g h).semantics := by
  rw [semantics_eq]
  exact Interpretation.fold_semantics g h

end Silmaril.Calculi.ForspMetaTree
