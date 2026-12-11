module

public import Silmaril.Calculi.ForspCategory.TreeInstitution.Defs
import Silmaril.Proofs.Calculi.ForspCategory.Trace

/-! # Composition and consequences of open equations and refinements -/

public section
namespace Silmaril.Calculi.ForspCategory

open CategoryTheory Forsp ForspTyped Elgot

/-- Trace inclusion transports each finite return under the very same specification. -/
theorem returns_mono {S D P W X : Type} {spec : PrimSpec S D P W} {t u : Open S D P W X} {x : X}
    (le : ITree.TraceLE t u) (ret : ForspITree.Returns spec t x) : ForspITree.Returns spec u x :=
  Proofs.returns_mono le ret

namespace Model

universe u

variable {A : Signature} (M : Model A) {f g f' g' : A.Code}

/-- Reduct is precomposition of the effectful program semantics by renaming. -/
theorem elgotFunctor_reduct {B : Signature} (σ : B ⟶ A)
    {m : Type → Type u} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
    (h : M.Handler m) :
    (M.reduct σ).elgotFunctor h = renamingFunctor σ ⋙ M.elgotFunctor h := by
  change renamingFunctor (σ ≫ M.names) ⋙
    (ForspElgot.Interpretation.mk (A := M.carriers) M.rules h).semantics = _
  rw [renamingFunctor_comp, Functor.assoc]
  rfl

/-- Extract a value once, after interpreting the whole public command. -/
theorem elgotFunctor_value {m : Type → Type u} [Monad m] [LawfulMonad m] [Iterate m]
    [LawfulElgotMonad m] (h : M.Handler m) (f : A.Code) (st : M.carriers.Store) :
    (ForspElgot.denoteValue M.rules h (rename M.names f).body).run.run st =
      (M.elgotFunctor h).map f.arrow (.ok st) >>= pure ∘ ForspElgot.valueResult := rfl

theorem open_eq_iff_le :
    M.openSat (.eq f g) ↔ M.openSat (.le f g) ∧ M.openSat (.le g f) :=
  ⟨fun h => ⟨fun x => (ITree.eq_iff_traceLE.mp (congrFun h x)).1,
    fun x => (ITree.eq_iff_traceLE.mp (congrFun h x)).2⟩,
    fun ⟨l, r⟩ => funext fun x => (l x).antisymm (r x)⟩

theorem openArrow_seq (p q : A.Code) (x : Partial.Outcome M.S M.D M.P M.W) :
    M.openArrow (p.seq q) x = ITree.bind (M.openArrow p x) (M.openArrow q) := by
  rw [openArrow, rename_seq]
  exact congrFun ((ForspElgot.openTree M.rules).semantics.map_comp
    (rename M.names p).arrow (rename M.names q).arrow) x

theorem open_le_seq (hf : M.openSat (.le f f')) (hg : M.openSat (.le g g')) :
    M.openSat (.le (f.seq g) (f'.seq g')) := by
  intro x
  rw [openArrow_seq, openArrow_seq]
  exact (hf x).bind hg

theorem open_eq_seq (hf : M.openSat (.eq f f')) (hg : M.openSat (.eq g g')) :
    M.openSat (.eq (f.seq g) (f'.seq g')) := by
  change M.openArrow _ = M.openArrow _ at hf hg ⊢
  funext x
  rw [openArrow_seq, openArrow_seq, hf, hg]

/-- Open equations hold in every Elgot interpretation on the list carriers. -/
theorem elgot_of_open_eq {m : Type → Type u} [Monad m] [LawfulMonad m] [Iterate m]
    [LawfulElgotMonad m] (h : M.Handler m)
    (eq : M.openSat (.eq f g)) :
    (M.elgotFunctor h).map f.arrow = (M.elgotFunctor h).map g.arrow := by
  unfold elgotFunctor
  rw [← ForspElgot.Interpretation.fold_semantics M.rules h]
  exact congrArg (ForspElgot.foldHom h).kleisli.map eq

/-- The converse needs a universe large enough to test the open request handler itself. -/
theorem open_eq_iff_all_handlers :
    M.openSat (.eq f g) ↔
      ∀ (m : Type → Type 1) [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
        (h : M.Handler m),
        (M.elgotFunctor h).map f.arrow = (M.elgotFunctor h).map g.arrow :=
  ⟨fun eq _ _ _ _ _ h => M.elgot_of_open_eq h eq, fun eq => eq _ ForspElgot.request⟩

theorem openArrow_returns (p : A.Code) (st : ListStore M.S M.D M.P M.W)
    (r : Partial.Outcome M.S M.D M.P M.W) :
    ForspITree.Returns M.spec (M.openArrow p (.ok st)) r ↔ M.meaning p st r := by
  rw [openArrow, openTree_ok]
  exact ForspITree.code_iff

theorem full_le_of_open (h : M.openSat (.le f g)) : M.full.Sat (.le f g) :=
  (M.full_le_iff f g).mpr fun st r hf => (M.openArrow_returns g st r).mp
    (returns_mono (h (.ok st)) ((M.openArrow_returns f st r).mpr hf))

theorem full_eq_of_open (h : M.openSat (.eq f g)) : M.full.Sat (.eq f g) :=
  Set.Subset.antisymm (M.full_le_of_open (M.open_eq_iff_le.mp h).1)
    (M.full_le_of_open (M.open_eq_iff_le.mp h).2)

/-- Sound for every primitive relation and every projection of input/output pairs. -/
theorem sat_of_open {ψ : Sentence A} (h : M.openSat ψ) : M.Sat ψ := by
  cases ψ with
  | eq _ _ => exact M.of_full _ (M.full_eq_of_open h)
  | le _ _ => exact M.of_full _ (M.full_le_of_open h)

end Model
end Silmaril.Calculi.ForspCategory
