module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FixedJ.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExit.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Model.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FiniteExit.Categorical.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Categorical.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.FreeCodes.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.TestModel.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Institution.Thms

/-! # Proofs: native ordered validity at one fixed computation functor -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open Region (packedExitType)
open LambdaSSA.Semantics.Categorical (denoteRegion RegionTypingCoherent packLabelExit unpackLabelExit
  packLabelExit_unpackLabelExit)
open LetIter.Semantics.Categorical (TypeModel InstructionModel TypingCoherent ofTypeModel ofInstructionModel)
open LetIter.Semantics.Categorical.Ordered.TraceModel (traceHomPreorder traceLaws)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)
open scoped MonoidalCategory

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))
local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (TSig G gsrc gtrg K P src trg a₀)))
local notation "MT" => ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg a₀))

section Fixed

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J] (M : TypeModel (Ty α) V) (ord : ∀ X Y : C, Preorder (X ⟶ Y))

/-- Model-wise order reflection through the label packing isomorphism, at a
fixed functor, type model and hom preorder. -/
theorem fixed_valid_iff_encode_proof {n : Nat} {β : BoundCtx (Ty α) n} {k : Nat} {E : Fin k → Ty α}
    (p q : FiniteExit Σ' (List.ofFn E) β) :
    FixedInterpretationValidity TEff.pure R J M ord p.toSSA_hasType q.toSSA_hasType ↔
      FixedInterpretationValidity TEff.pure R J M ord
        (L := fun _ : Fin 1 => packedExitType (List.ofFn E)) p.encode.endpoint.typed
        q.encode.endpoint.typed := by
  constructor
  · intro hv inst laws coh shared pure sound
    let _ := ord
    have := RegionTypingCoherent.freeCodes (Φ := Σ') J M
    have h := hv laws coh shared pure sound
    change denoteRegion J M (p.encode.toSSA_hasType (L := [packedExitType (List.ofFn E)]) (exit := 0) rfl) ≤
      denoteRegion J M (q.encode.toSSA_hasType (L := [packedExitType (List.ofFn E)]) (exit := 0) rfl)
    rw [FiniteExit.denote_encode J M p, FiniteExit.denote_encode J M q]
    exact laws.comp_mono h le_rfl
  · intro hv inst laws coh shared pure sound
    let _ := ord
    have := RegionTypingCoherent.freeCodes (Φ := Σ') J M
    have h := hv laws coh shared pure sound
    change denoteRegion J M (p.encode.toSSA_hasType (L := [packedExitType (List.ofFn E)]) (exit := 0) rfl) ≤
      denoteRegion J M (q.encode.toSSA_hasType (L := [packedExitType (List.ofFn E)]) (exit := 0) rfl) at h
    rw [FiniteExit.denote_encode J M p, FiniteExit.denote_encode J M q] at h
    have h' := laws.comp_mono h (le_refl (J.map (unpackLabelExit M (List.ofFn E))))
    simpa only [Category.assoc, ← J.map_comp, packLabelExit_unpackLabelExit, J.map_id,
      Category.comp_id] using h'

/-- **Completeness at a test-reflecting fixed functor**: validity at `J`, `M`,
`ord` reflects to the packed encodings; in the instruction model of each test
assignment the packed endpoint order is compiled LetCase order, which includes
the runs; runs give compiled refinement (`kctx_iff_runs`), hence native
ordered replay (`FiniteExit.exitLe_iff_refine`). -/
theorem exitLe_of_testReflectingAt_proof (hJ : TestReflectingAt G gsrc gtrg K P src trg a₀ J M ord)
    {n : Nat} {β : BoundCtx (Ty α) n} {k : Nat} {E : Fin k → Ty α} (p q : FiniteExit Σ' (List.ofFn E) β)
    (h : FixedInterpretationValidity TEff.pure R J M ord p.toSSA_hasType q.toSSA_hasType) :
    ExitLe β (List.ofFn E) p.toSSA q.toSSA := by
  have hp : FixedInterpretationValidity TEff.pure R J M ord
      (L := fun _ : Fin 1 => packedExitType (List.ofFn E)) p.encode.endpoint.typed
      q.encode.endpoint.typed := (fixed_valid_iff_encode_proof J M ord p q).mp h
  refine (p.exitLe_iff_refine q).mpr ((kctx_iff_runs p.encode.toLetCase.2 q.encode.toLetCase.2).mpr fun δ ρ => ?_)
  obtain ⟨shared, laws, hδ⟩ := hJ
  obtain ⟨inst, coh, pure, sound, refl⟩ := hδ δ
  let _ : InstructionModel J M Σ' := inst
  let _ := ord
  have hv := hp laws coh shared pure sound
  exact refl p.encode q.encode
    ((Endpoint.denote_le_iff_code J M laws _ _ p.encode q.encode rfl rfl).mp hv) ρ

end Fixed

/-- **The canonical test functor is test-reflecting.** Every canonical test
model has the same pure category `Type`, computation functor `JT`, code
objects `MT`, tensor comparisons and hom preorder; only the instruction
interpretation `testModel δ` varies, and its compiled LetCase arrows are the
runs (`trun_le_of_testArrow`). -/
theorem testReflectingAt_trace_proof :
    TestReflectingAt G gsrc gtrg K P src trg a₀ JT MT (fun X Y => traceHomPreorder X Y) :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, traceLaws, fun δ => ⟨ofInstructionModel (CVal α Σ') (testModel δ),
    testModel_coherent δ, testModel_pure δ, testModel_sound δ, fun c d hle ρ => by
      rw [← denote_caseIter, ← denote_caseIter] at hle
      exact trun_le_of_testArrow δ c.toLetCase.2 d.toLetCase.2 hle ρ⟩⟩

omit [∀ k, Preorder (P k)] in
theorem collapse_le_proof {X Y : Kleisli (ofTypeMonad Collapse)} (f g : X ⟶ Y) : f ≤ g := le_refl ()

/-- **The collapsed functor admits models of the class**, on the canonical code
objects `MT` and with the same tensor comparisons: every condition holds
because each hom-set of the collapsed computation category is a singleton
(pure primitives reuse the value maps of a canonical test model). -/
theorem collapse_admits_proof :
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
  ⟨fun _ _ => ⟨rfl, rfl⟩, ⟨fun _ _ => collapse_le_proof _ _, fun _ {_ _ _ _} _ => collapse_le_proof _ _,
    fun _ _ => collapse_le_proof _ _, fun _ => collapse_le_proof _ _⟩, collapseInstructions,
    fun _ _ => Subsingleton.elim _ _,
    fun f hf => (testModel_pure (fun _ => true) f hf).imp fun _ _ => Subsingleton.elim _ _,
    fun _ _ _ => collapse_le_proof _ _⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.Native

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered

open CategoryTheory CategoryTheory.Limits
open LambdaSSA.Acyclic (FiniteExit)
open LambdaSSA.Acyclic.Native (FixedRegionValidity)
open LambdaSSA.Semantics.Categorical (RegionTypingCoherent)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)

variable {α : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type} {Pl : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (Pl k)]
  {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J]

/-- Fixed-functor validity of a written sentence is satisfaction in every
admissible ordered region model over that functor: a model of the class
gives an admissible model with region coherence over free type codes, and
conversely. -/
theorem fixedValid_iff_admissible_proof (e : ExitInequality (tsig G gsrc gtrg K Pl src trg a₀)) :
    FixedRegionValidity TEff.pure (LetCase.Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc)
        (gtrg := gtrg) (K := K) (P := Pl) (src := src) (trg := trg) (a₀ := a₀))) J
        e.2.1.toSSA_hasType e.2.2.toSSA_hasType ↔
      ∀ M : OrderedRegionModel J (tsig G gsrc gtrg K Pl src trg a₀), Admissible M →
        RegionLe J M (nativeSentence e) := by
  constructor
  · intro h M hM
    exact @h M.model.types M.order.ord M.model.instructions M.order.laws hM.coherent hM.shared hM.pure
      hM.sound
  · intro h M ord inst laws coh shared pure sound
    exact h ⟨⟨M, inst, RegionTypingCoherent.freeCodes (Φ := TSig G gsrc gtrg K Pl src trg a₀) J M⟩,
      ⟨ord, laws⟩⟩ ⟨coh, shared, pure, sound⟩

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered
