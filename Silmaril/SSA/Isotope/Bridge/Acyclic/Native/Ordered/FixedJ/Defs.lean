module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.Complete.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Ctx.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.TestModel.Thms
public import Silmaril.Semantics.Categories.Thms

/-! # Native ordered validity at one fixed computation functor

`OrderedRegionValidity pe R hr hs` quantifies over every pure category `V`,
computation category `C` and strong Elgot Freyd functor `J : V ⥤ C` of the
locally small class. Here `J` is fixed:

- `FixedInterpretationValidity pe R J M ord hr hs`: also the type model `M`
  (the code objects) and the hom preorder `ord` are fixed. Only the
  instruction interpretation varies, subject to the class conditions (order
  laws, typing coherence, shared tensor comparisons, pure primitives,
  primitive refinements);
- `FixedRegionValidity pe R J hr hs`: every `M` and `ord` over the fixed `J`.

Two fixed functors are singled out:

- `Collapse` is the terminal monad (`Collapse X = PUnit`), with its trivial
  Elgot iteration. `JCollapse` is its Kleisli functor on `Type`. It has the
  same pure category as the canonical test functor, but every hom-set of its
  computation category is a singleton, so it identifies all region arrows.
  `collapseInstructions` interprets the test signature there on the
  canonical code objects;
- `TestReflectingAt J M ord` (over the test signature `TSig`) is a sufficient
  separation criterion at `J`. It requires the shared tensor comparisons, the
  order laws, and, for each test assignment `δ`, an instruction model of the
  class at `J`, `M`, `ord` whose compiled LetCase order includes the test runs
  at `δ`. `TestReflecting J` asks for some `M` and `ord` with this property.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open LambdaSSA.Semantics.Categorical (denoteRegion)
open LetIter.Semantics.Categorical (TypeModel InstructionModel TypingCoherent)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open scoped MonoidalCategory

section Fixed

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]
  {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C]

/-- Native ordered validity at a fixed functor `J`, type model `M` and hom
preorder `ord`: only the instruction interpretation varies over the class. -/
def FixedInterpretationValidity (pe : ε) (R : LetIter.LocallyNameless.TypedRelation Empty Φ (Ty α))
    (J : V ⥤ C) [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
    (M : TypeModel (Ty α) V) (ord : ∀ X Y : C, Preorder (X ⟶ Y))
    {r r' : LambdaSSA.Region Φ} {labels n : Nat} {L : Fin labels → Ty α} {β : BoundCtx (Ty α) n}
    (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L))
    (hr' : LambdaSSA.Region.HasType β.toList r' (List.ofFn L)) : Prop :=
  ∀ [InstructionModel J M Φ],
    (letI := ord; LetIter.Semantics.Categorical.Ordered.Laws C) →
    TypingCoherent (ν := Empty) J M Φ →
    (∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
      Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e) →
    (∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map p) →
    (letI := ord
     ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {x y : ITm Empty Φ m} {B : Ty α}, R γ x y B →
      ∀ (dx : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) γ x B) (dy : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) γ y B),
        LetIter.Semantics.Categorical.denote J M dx ≤ LetIter.Semantics.Categorical.denote J M dy) →
    letI := ord
    denoteRegion J M hr ≤ denoteRegion J M hr'

/-- Native ordered validity at a fixed functor `J`: every type model, hom
preorder and instruction interpretation of the class over `J`. -/
def FixedRegionValidity (pe : ε) (R : LetIter.LocallyNameless.TypedRelation Empty Φ (Ty α))
    (J : V ⥤ C) [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
    {r r' : LambdaSSA.Region Φ} {labels n : Nat} {L : Fin labels → Ty α} {β : BoundCtx (Ty α) n}
    (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L))
    (hr' : LambdaSSA.Region.HasType β.toList r' (List.ofFn L)) : Prop :=
  ∀ (M : TypeModel (Ty α) V) (ord : ∀ X Y : C, Preorder (X ⟶ Y)),
    FixedInterpretationValidity pe R J M ord hr hr'

end Fixed

section Collapse

/-- The terminal monad: every computation collapses to its single value. -/
def Collapse (_ : Type) : Type := PUnit

instance : Monad Collapse where
  pure _ := PUnit.unit
  bind _ _ := PUnit.unit

instance : LawfulMonad Collapse := LawfulMonad.mk' Collapse
  (id_map := fun _ => rfl) (pure_bind := fun _ _ => rfl) (bind_assoc := fun _ _ _ => rfl)

instance : Silmaril.Elgot.Iterate Collapse where
  iter _ _ := PUnit.unit

instance : Silmaril.Elgot.LawfulElgotMonad Collapse where
  fixpoint _ := rfl
  naturality _ _ := rfl
  codiagonal _ := rfl
  uniformity _ _ _ _ := rfl

/-- The Kleisli functor of the terminal monad on `Type`. -/
abbrev JCollapse := Kleisli.Adjunction.toKleisli (ofTypeMonad Collapse)

/-- Every hom-set of the collapsed computation category is a singleton. -/
instance collapseSubsingleton (X Y : Kleisli (ofTypeMonad Collapse)) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => rfl⟩

/-- The (only) hom preorder of the collapsed computation category. -/
instance collapseHomPreorder (X Y : Kleisli (ofTypeMonad Collapse)) : Preorder (X ⟶ Y) :=
  Preorder.lift (fun _ => ())

section TSig

open LetCase.Structural.Finite.Stop.PureAtom (CVal)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)

variable {α : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

/-- The collapsed interpretation of the test signature on the canonical code
objects (`ofTypeModel (CVal α Σ')`): every instruction is the unique arrow. -/
@[reducible] noncomputable def collapseInstructions :
    InstructionModel JCollapse (LetIter.Semantics.Categorical.ofTypeModel
      (CVal α (TSig G gsrc gtrg K P src trg a₀))) (TSig G gsrc gtrg K P src trg a₀) where
  denote _ := Kleisli.Hom.mk (TypeCat.ofHom fun _ => PUnit.unit)

end TSig

end Collapse

section TSig

open LetCase.Structural.Finite.Stop.PureAtom (CVal)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)

variable {α : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]
  {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀

variable (G gsrc gtrg K P src trg a₀) in
/-- **Test reflection at a fixed functor, type model and hom preorder**: the
class conditions that do not mention instructions hold, and every test
assignment `δ` has an instruction model of the class whose compiled LetCase
order (on all written single-exit code) includes the runs at `δ`. -/
def TestReflectingAt (J : V ⥤ C) [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
    (M : TypeModel (Ty α) V) (ord : ∀ X Y : C, Preorder (X ⟶ Y)) : Prop :=
  (∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
      Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e) ∧
  (letI := ord; LetIter.Semantics.Categorical.Ordered.Laws C) ∧
  ∀ δ : LetCase.Structural.Finite.Stop.PureAtom.Code Σ' → Bool,
    ∃ _ : InstructionModel J M Σ',
      TypingCoherent (ν := Empty) J M Σ' ∧
      (∀ f : Σ', IsPure TEff.pure f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
        InstructionModel.denote (J := J) (M := M) f = J.map p) ∧
      (letI := ord
       ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {x y : ITm Empty Σ' m} {B : Ty α},
        LetCase.Ordered.embedTheory tTheory γ x y B →
        ∀ (dx : IDer Σ' (Ctx.nil : Ctx Empty (Ty α)) γ x B)
          (dy : IDer Σ' (Ctx.nil : Ctx Empty (Ty α)) γ y B),
          LetIter.Semantics.Categorical.denote J M dx ≤ LetIter.Semantics.Categorical.denote J M dy) ∧
      (letI := ord
       ∀ {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α} (c d : Code Σ' β A),
        LetCase.Semantics.Categorical.denote J M c.toLetCase.2 ≤
            LetCase.Semantics.Categorical.denote J M d.toLetCase.2 →
          ∀ ρ : Silmaril.Isotope.Semantics.BoundEnv (CVal α Σ') β,
            Tagged.outcomes (trun δ c.toLetCase.2 ρ) ⊆ Tagged.outcomes (trun δ d.toLetCase.2 ρ))

variable (G gsrc gtrg K P src trg a₀) in
/-- **Test reflection at a fixed functor**: some type model and hom preorder
over `J` reflect the test runs. -/
def TestReflecting (J : V ⥤ C) [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J] : Prop :=
  ∃ (M : TypeModel (Ty α) V) (ord : ∀ X Y : C, Preorder (X ⟶ Y)),
    TestReflectingAt G gsrc gtrg K P src trg a₀ J M ord

end TSig

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
