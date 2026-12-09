module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FixedJ.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExit.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Reflection.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.TestModel.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FixedJ

/-! # Native ordered validity at one fixed computation functor

For written finite-exit structured λSSA `p q : FiniteExit Σ' (List.ofFn E) β`
over the test signature `TSig` at `TEff.pure`, `FiniteExit.exitLe_iff_valid`
identifies native ordered replay `ExitLe` with `OrderedRegionValidity`, which
quantifies over every computation functor `J`. This file separates two
fixed-`J` questions.

**An arbitrary fixed `J` does not reflect.** `JCollapse` is the Kleisli
functor of the terminal monad on `Type`, the pure category of the canonical
test functor. Every hom-set of its computation category is a singleton:

- `fixedRegionValidity_collapse`: every inequality between typed regions is
  valid at `JCollapse`;
- `collapse_admits`: this is not vacuous. `JCollapse` admits models of the
  class on the canonical code objects `MT`, with the same tensor comparisons;
- `reflected_holds_collapse`: in reflected-model form, every admissible ordered
  region model over `JCollapse` satisfies every packed sentence;
- `not_testReflecting_collapse`: any pair without native ordered replay shows
  that `JCollapse` is not test-reflecting. `FixedJExample` instantiates this
  with two equal-payload exits swapped, and with a strict request key.

**A chosen `J` does reflect.** All canonical PreTest ordered models share the
pure category `Type`, the functor `JT`, the code objects `MT`, the tensor
comparisons (`rfl`) and the hom preorder `traceHomPreorder`. Only the test
assignment `δ` of the instruction model `testModel δ` varies. Gathering these
models at the one fixed `JT` and replaying the `kctx` readback gives:

- `TestReflectingAt.exitLe` (**sufficient separation criterion**): at a
  test-reflecting `J`, `M`, `ord`, validity of the written multi-exit
  endpoints gives `ExitLe`. Validity reflects to the packed encodings model by
  model (`FiniteExit.fixed_valid_iff_encode`); in the instruction model of
  each `δ` the packed order is compiled LetCase order, which includes the
  runs; runs give compiled refinement (`kctx_iff_runs`), hence `ExitLe`
  (`FiniteExit.exitLe_iff_refine`);
- `testReflectingAt_trace`: `JT`, `MT`, `traceHomPreorder` is test-reflecting;
- **`FiniteExit.exitLe_iff_traceValid`**: `ExitLe` is exactly validity at the
  fixed `JT`, `MT`, `traceHomPreorder`, where only the instruction
  interpretation varies. `exitLe_iff_fixedValid_trace` gives the same at the
  fixed `JT`, and `valid_iff_fixedValid_trace` states that validity at `JT`
  alone is full `OrderedRegionValidity`;
- `exitLe_iff_reflected_trace`: in reflected-model form, `ExitLe` holds
  exactly when every admissible ordered region model over `JT` satisfies the
  packed sentence in its posetal reflection (`exit_holds_reflected`).

Scope: written acyclic finite-exit code with outward exits, `TSig`,
`TEff.pure`. The separation criterion is sufficient, not necessary. It asks
for one fixed type model and hom preorder that work for all test assignments.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open Region (packedExitType)
open LetIter.Semantics.Categorical (TypeModel InstructionModel TypingCoherent ofTypeModel)
open LetIter.Semantics.Categorical.Ordered.TraceModel (traceHomPreorder)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)
open scoped MonoidalCategory

section Generic

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
  {Rl : LetIter.LocallyNameless.TypedRelation Empty Φ (Ty α)}
  {r r' : Region Φ} {labels n : Nat} {L : Fin labels → Ty α} {β : BoundCtx (Ty α) n}
  {hr : Region.HasType β.toList r (List.ofFn L)} {hr' : Region.HasType β.toList r' (List.ofFn L)}
  {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C]

/-- Validity over every functor gives validity at each fixed functor. -/
theorem _root_.Silmaril.Isotope.Morphism.SSAIter.OrderedRegionValidity.fixed
    (h : Morphism.SSAIter.OrderedRegionValidity pe Rl hr hr') (J : V ⥤ C) [StrongElgotFreydCategory J]
    [FreydCategory.CentralUnit J] : FixedRegionValidity pe Rl J hr hr' :=
  fun M ord _ laws coh shared pure sound => h J M ord laws coh shared pure sound

theorem FixedRegionValidity.interp {J : V ⥤ C} [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
    (h : FixedRegionValidity pe Rl J hr hr') (M : TypeModel (Ty α) V) (ord : ∀ X Y : C, Preorder (X ⟶ Y)) :
    FixedInterpretationValidity pe Rl J M ord hr hr' :=
  h M ord

end Generic

section CollapseGeneric

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

theorem collapse_le {X Y : Kleisli (ofTypeMonad Collapse)} (f g : X ⟶ Y) : f ≤ g := le_refl ()

/-- **Every inequality is valid at the collapsed functor.** -/
theorem fixedRegionValidity_collapse (pe : ε) (Rl : LetIter.LocallyNameless.TypedRelation Empty Φ (Ty α))
    {r r' : Region Φ} {labels n : Nat} {L : Fin labels → Ty α} {β : BoundCtx (Ty α) n}
    (hr : Region.HasType β.toList r (List.ofFn L)) (hr' : Region.HasType β.toList r' (List.ofFn L)) :
    FixedRegionValidity pe Rl JCollapse hr hr' :=
  fun _ _ _ _ _ _ _ _ => le_of_eq (Subsingleton.elim _ _)

end CollapseGeneric

variable {α : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))
local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (TSig G gsrc gtrg K P src trg a₀)))
local notation "MT" => ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg a₀))

/-- **The collapsed functor admits models of the class** on the canonical code
objects, with the same tensor comparisons. -/
theorem collapse_admits :
    (∀ X Y : Type, ∃ e : JCollapse.obj X ⊗ JCollapse.obj Y = JCollapse.obj (X ⊗ Y),
      Functor.StrongPremonoidal.tensorIso (J := JCollapse) X Y = eqToIso e) ∧
    LetIter.Semantics.Categorical.Ordered.Laws (Kleisli (ofTypeMonad Collapse)) ∧
    ∃ _ : InstructionModel JCollapse MT Σ', TypingCoherent (ν := Empty) JCollapse MT Σ' ∧
      (∀ f : Σ', IsPure TEff.pure f → ∃ p : (MT).obj (instrSrc f) ⟶ (MT).obj (instrTrg f),
        InstructionModel.denote (J := JCollapse) (M := MT) f = JCollapse.map p) ∧
      (∀ {m : Nat} {γ : BoundCtx (Ty α) m} {x y : LetIter.LocallyNameless.Tm Empty Σ' m} {B : Ty α},
        LetCase.Ordered.embedTheory tTheory γ x y B →
        ∀ (dx : LetIter.LocallyNameless.Derivation Σ' (Ctx.nil : Ctx Empty (Ty α)) γ x B)
          (dy : LetIter.LocallyNameless.Derivation Σ' (Ctx.nil : Ctx Empty (Ty α)) γ y B),
          LetIter.Semantics.Categorical.denote JCollapse MT dx ≤
            LetIter.Semantics.Categorical.denote JCollapse MT dy) :=
  collapse_admits_proof

section Fixed

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J] {M : TypeModel (Ty α) V} {ord : ∀ X Y : C, Preorder (X ⟶ Y)}
  {n : Nat} {β : BoundCtx (Ty α) n} {k : Nat} {E : Fin k → Ty α}

variable (J M ord) in
/-- Model-wise order reflection through the label packing isomorphism, at a
fixed functor, type model and hom preorder. -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.FiniteExit.fixed_valid_iff_encode
    (p q : FiniteExit Σ' (List.ofFn E) β) :
    FixedInterpretationValidity TEff.pure R J M ord p.toSSA_hasType q.toSSA_hasType ↔
      FixedInterpretationValidity TEff.pure R J M ord
        (L := fun _ : Fin 1 => packedExitType (List.ofFn E)) p.encode.endpoint.typed
        q.encode.endpoint.typed :=
  fixed_valid_iff_encode_proof J M ord p q

/-- Native ordered replay is valid at every fixed functor. -/
theorem ExitLe.fixed_sound {p q : FiniteExit Σ' (List.ofFn E) β}
    (h : ExitLe β (List.ofFn E) p.toSSA q.toSSA) :
    FixedRegionValidity TEff.pure R J p.toSSA_hasType q.toSSA_hasType :=
  Morphism.SSAIter.OrderedRegionValidity.fixed (h.sound _ _) J

/-- **Sufficient separation criterion**: at a test-reflecting fixed functor,
type model and hom preorder, validity of the written multi-exit endpoints is
native ordered replay. -/
theorem TestReflectingAt.exitLe (hJ : TestReflectingAt G gsrc gtrg K P src trg a₀ J M ord)
    (p q : FiniteExit Σ' (List.ofFn E) β)
    (h : FixedInterpretationValidity TEff.pure R J M ord p.toSSA_hasType q.toSSA_hasType) :
    ExitLe β (List.ofFn E) p.toSSA q.toSSA :=
  exitLe_of_testReflectingAt_proof J M ord hJ p q h

theorem TestReflectingAt.exitLe_iff (hJ : TestReflectingAt G gsrc gtrg K P src trg a₀ J M ord)
    (p q : FiniteExit Σ' (List.ofFn E) β) :
    ExitLe β (List.ofFn E) p.toSSA q.toSSA ↔
      FixedInterpretationValidity TEff.pure R J M ord p.toSSA_hasType q.toSSA_hasType :=
  ⟨fun h => h.fixed_sound.interp M ord, hJ.exitLe p q⟩

/-- At a test-reflecting fixed functor, fixed validity is native ordered replay. -/
theorem TestReflecting.exitLe_iff (hJ : TestReflecting G gsrc gtrg K P src trg a₀ J)
    (p q : FiniteExit Σ' (List.ofFn E) β) :
    ExitLe β (List.ofFn E) p.toSSA q.toSSA ↔
      FixedRegionValidity TEff.pure R J p.toSSA_hasType q.toSSA_hasType :=
  ⟨ExitLe.fixed_sound, fun h => hJ.elim fun M ⟨ord, hM⟩ => hM.exitLe p q (h.interp M ord)⟩

end Fixed

/-- **The canonical test functor is test-reflecting**, at its canonical code
objects and trace order: only the test assignment varies. -/
theorem testReflectingAt_trace :
    TestReflectingAt G gsrc gtrg K P src trg a₀ JT MT (fun X Y => traceHomPreorder X Y) :=
  testReflectingAt_trace_proof

theorem testReflecting_trace : TestReflecting G gsrc gtrg K P src trg a₀ JT :=
  ⟨MT, fun X Y => traceHomPreorder X Y, testReflectingAt_trace⟩

variable {n : Nat} {β : BoundCtx (Ty α) n} {k : Nat} {E : Fin k → Ty α}

/-- **Completeness at one explicit fixed functor, code model and order**:
native ordered replay is validity at `JT`, `MT`, `traceHomPreorder`. -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.FiniteExit.exitLe_iff_traceValid
    (p q : FiniteExit Σ' (List.ofFn E) β) :
    ExitLe β (List.ofFn E) p.toSSA q.toSSA ↔
      FixedInterpretationValidity TEff.pure R JT MT (fun X Y => traceHomPreorder X Y)
        p.toSSA_hasType q.toSSA_hasType :=
  testReflectingAt_trace.exitLe_iff p q

theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.FiniteExit.exitLe_iff_fixedValid_trace
    (p q : FiniteExit Σ' (List.ofFn E) β) :
    ExitLe β (List.ofFn E) p.toSSA q.toSSA ↔
      FixedRegionValidity TEff.pure R JT p.toSSA_hasType q.toSSA_hasType :=
  testReflecting_trace.exitLe_iff p q

/-- Validity at the one fixed functor `JT` is validity at every functor. -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.FiniteExit.valid_iff_fixedValid_trace
    (p q : FiniteExit Σ' (List.ofFn E) β) :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R p.toSSA_hasType q.toSSA_hasType ↔
      FixedRegionValidity TEff.pure R JT p.toSSA_hasType q.toSSA_hasType :=
  (p.exitLe_iff_valid q).symm.trans (p.exitLe_iff_fixedValid_trace q)

/-- **The collapsed functor is not test-reflecting** once some pair has no
native ordered replay. -/
theorem not_testReflecting_collapse {p q : FiniteExit Σ' (List.ofFn E) β}
    (h : ¬ ExitLe β (List.ofFn E) p.toSSA q.toSSA) :
    ¬ TestReflecting G gsrc gtrg K P src trg a₀ JCollapse :=
  fun hJ => h ((hJ.exitLe_iff p q).mpr (fixedRegionValidity_collapse _ _ _ _))

end Silmaril.Isotope.LambdaSSA.Acyclic.Native

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered

open CategoryTheory CategoryTheory.Limits
open LambdaSSA.Acyclic (FiniteExit)
open LambdaSSA.Acyclic.Native (FixedRegionValidity JCollapse ExitLe)
open LetIter.Semantics.Categorical.Ordered.TraceModel (traceHomPreorder)
open LetCase.Structural.Finite.Stop.PureAtom (CObs)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)

variable {α : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type} {Pl : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (Pl k)]

local notation "Rt" => LetCase.Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := Pl) (src := src) (trg := trg) (a₀ := a₀))
local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (TSig G gsrc gtrg K Pl src trg a₀)))

section Fixed

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J]

/-- **Fixed-functor validity is satisfaction in every admissible model** over
that functor. -/
theorem fixedValid_iff_admissible (e : ExitInequality (tsig G gsrc gtrg K Pl src trg a₀)) :
    FixedRegionValidity TEff.pure Rt J e.2.1.toSSA_hasType e.2.2.toSSA_hasType ↔
      ∀ M : OrderedRegionModel J (tsig G gsrc gtrg K Pl src trg a₀), Admissible M →
        RegionLe J M (nativeSentence e) :=
  fixedValid_iff_admissible_proof J e

/-- **Fixed-functor validity in reflected-model form**: every admissible model
over `J` satisfies the packed LetCase sentence in its posetal reflection. -/
theorem fixedValid_iff_reflected (e : ExitInequality (tsig G gsrc gtrg K Pl src trg a₀)) :
    FixedRegionValidity TEff.pure Rt J e.2.1.toSSA_hasType e.2.2.toSSA_hasType ↔
      ∀ M : OrderedRegionModel J (tsig G gsrc gtrg K Pl src trg a₀), Admissible M →
        Refinement.Pair.Holds M.reflectedAlgebra (packedPair e) :=
  (fixedValid_iff_admissible J e).trans (forall₂_congr fun M _ => exit_holds_reflected M e)

end Fixed

/-- **Native ordered replay is reflected satisfaction over the one functor
`JT`**. -/
theorem exitLe_iff_reflected_trace (e : ExitInequality (tsig G gsrc gtrg K Pl src trg a₀)) :
    ExitLe e.1.ctx (List.ofFn e.1.exits) e.2.1.toSSA e.2.2.toSSA ↔
      ∀ M : OrderedRegionModel JT (tsig G gsrc gtrg K Pl src trg a₀), Admissible M →
        Refinement.Pair.Holds M.reflectedAlgebra (packedPair e) :=
  (e.2.1.exitLe_iff_fixedValid_trace e.2.2).trans (fixedValid_iff_reflected _ e)

/-- At the collapsed functor every admissible model satisfies every packed
sentence in its reflection. -/
theorem reflected_holds_collapse (e : ExitInequality (tsig G gsrc gtrg K Pl src trg a₀))
    (M : OrderedRegionModel JCollapse (tsig G gsrc gtrg K Pl src trg a₀)) (hM : Admissible M) :
    Refinement.Pair.Holds M.reflectedAlgebra (packedPair e) :=
  (fixedValid_iff_reflected JCollapse e).mp (LambdaSSA.Acyclic.Native.fixedRegionValidity_collapse _ _ _ _) M hM

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered
