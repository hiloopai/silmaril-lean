module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms
public import Silmaril.Semantics.ElgotMonads.Thms
public import Silmaril.Raw.SSA.Isotope.LetIter.LocallyNameless.Refinement

/-! # A non-discrete ordered model: the Kleisli category of the powerset Elgot monad

`KS` is the Kleisli category of Mathlib's `SetM` on `Type`, with the existing
strong Elgot Freyd structure (`Kleisli.Type.strongElgotFreydCategory`). Its
iteration is the least fixed point (`Elgot.Nondet.Runs`). `setHomPreorder` is
pointwise inclusion of result sets.

`Coin` is a signature with one effectful instruction `flip : unit → unit + unit`,
interpreted (`coinModel`) as both injections. `flipRel` is the primitive
refinement `inl () ⊑ flip ()`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered.SetModel

open CategoryTheory CategoryTheory.Limits

/-- The Kleisli category of the powerset monad. -/
abbrev KS := Kleisli (ofTypeMonad SetM.{0})

/-- Pointwise inclusion of result sets. -/
instance setHomPreorder (X Y : KS) : Preorder (X ⟶ Y) where
  le f g := ∀ x, SetM.run (f.of x) ⊆ SetM.run (g.of x)
  le_refl _ _ := subset_rfl
  le_trans _ _ _ hf hg x := (hf x).trans (hg x)

/-- One nondeterministic instruction. -/
inductive Coin where
  | flip

instance : HasTy Coin (Ty Empty) := ⟨fun _ => Silmaril.unit, fun _ => Silmaril.coprod Silmaril.unit Silmaril.unit⟩

instance : HasEff Coin Bool := ⟨fun _ => true⟩

/-- Atom interpretation (there are no atoms). -/
abbrev atoms : Empty → Type := fun _ => PEmpty

/-- `flip ()` may return either injection. -/
def coinModel : Isotope.Semantics.InstructionModel (Ty.denote atoms) Coin SetM.{0} where
  eval _ _ := ({Sum.inl PUnit.unit, Sum.inr PUnit.unit} : Set (PUnit ⊕ PUnit))

/-- The powerset Kleisli embedding. -/
abbrev JS := Kleisli.Adjunction.toKleisli (ofTypeMonad SetM.{0})

/-- The free type interpretation in `Type`. -/
noncomputable abbrev MS := ofTypeModel (Ty.denote atoms)

/-- `coinModel` as Kleisli arrows. -/
noncomputable instance coinInstructions : InstructionModel JS MS Coin :=
  ofInstructionModel (Ty.denote atoms) coinModel

/-- The primitive refinement `inl () ⊑ flip ()`. -/
def flipRel : LetIter.LocallyNameless.TypedRelation Empty Coin (Ty Empty) :=
  fun _ a b A => a = .inl .unit ∧ b = .op .flip .unit ∧ A = Silmaril.coprod Silmaril.unit Silmaril.unit

end Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered.SetModel
