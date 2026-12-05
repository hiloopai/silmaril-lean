module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Iter.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.LocallySmallValidity.Defs

/-! # Native agreement of two positional tables in the repaired class

`Table.NativeAgree pe p i q j da db`: in every model of the repaired locally
small class (the class of `RepairedLocallySmallValidity`), entering table `p`
at block `i` with the value of `da` and entering `q` at `j` with the value of
`db` give equal native arrows `entry ≫ resultAt`, at the shared ordered exit
interface `L`. Back edges are allowed; nothing is unfolded.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Positional

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open LetIter.Semantics.Categorical (TypeModel InstructionModel TypingCoherent denote)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {L : LCtx τ} {np nq : Nat} {m : Nat} {β : BoundCtx τ m} {a b : ITm Empty Φ m}

def Table.NativeAgree (p : Table Φ L np) (i : Fin np) (q : Table Φ L nq) (j : Fin nq)
    (da : IDer Φ (Ctx.nil : Ctx Empty τ) β a (p.types i))
    (db : IDer Φ (Ctx.nil : Ctx Empty τ) β b (q.types j)) : Prop :=
  ∀ {V C : Type 1} [Category.{0} V] [Category.{0} C]
    [CartesianMonoidalCategory V] [SymmetricCategory V]
    [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
    [HasFiniteCoproducts V] [HasFiniteCoproducts C]
    [DistributiveTensor V] [DistributivePremonoidalCategory C]
    [Iteration C] [ElgotCategory C] (J : V ⥤ C)
    [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
    (M : TypeModel τ V) [InstructionModel J M Φ],
    TypingCoherent (ν := Empty) J M Φ →
    (∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
      Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e) →
    (∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p) →
    denote J M da ≫ p.resultAt J M i = denote J M db ≫ q.resultAt J M j

end Silmaril.Isotope.LambdaSSA.Acyclic.Positional
