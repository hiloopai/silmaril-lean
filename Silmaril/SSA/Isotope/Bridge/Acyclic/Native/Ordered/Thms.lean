module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.Complete.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Ctx.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered

/-! # Ordered validity of outward ΛSSA endpoints, through compiled LetCase

This carries the total keyed LetCase refinement reflection (`kctx_iff_*`) back
to the **written** acyclic λSSA regions. The native statement is the existing
`Morphism.SSAIter.OrderedRegionValidity pe R` at the endpoint typings (exit
layout `[A]`, `L := fun _ : Fin 1 => A`): in every model of the locally small
ordered strong Elgot class (chosen hom preorder with `Ordered.Laws`, primitive
refinements `R` holding), the **native region arrows** `denoteRegion` are
ordered. It is semantic and about the regions themselves; no translation
appears in it.

**Three distinct relations.**
- *Native ordered validity* (`OrderedRegionValidity`): the native region
  arrows of `p.region`, `q.region` are ordered in every ordered model.
- *Translated ordered validity* (`OrderedLocallySmallValidity` of the
  compiled LetCase derivations `c.toLetCase.2`, `d.toLetCase.2`).
- *Translated refinement* (`Refinement TEff.pure Γ₀ (caseTheory tTheory)` of
  the compiled LetCase terms): derivability in LetCase, **not** a native λSSA
  derivation.

**Results.**
- `Endpoint.denote_le_iff_code` (any signature over `Ty α`, one ordered
  model): the native arrows are ordered exactly when the compiled LetCase
  arrows of any exact code witnesses are (`Endpoint.denote_code`: the context
  comparison is an isomorphism and the singleton exit injection has a
  retraction; region coherence holds over free type codes,
  `RegionTypingCoherent.freeCodes`);
- `Endpoint.orderedRegionValidity_of_code` (any signature, purity test and
  primitive refinements): translated ordered validity gives native ordered
  validity (model by model);
- for the test signature `TSig` (free pure generators, the test, visible
  requests with any reply types, `abort` through empty replies) at
  `TEff.pure` and `tTheory`, any input context:
  - **`Endpoint.orderedRegionValidity_iff_refine`**: native ordered validity
    is exactly translated refinement of the compiled code. Reflection goes
    through the test models, which are ordered models of the class
    (`testModel_coherent`, `testModel_pure`, `testModel_sound`): their LetCase
    arrows are the runs (`trun_le_of_testArrow`), and runs give refinement
    (`kctx_iff_runs`);
  - `Endpoint.orderedRegionValidity_iff_compiledValid`: exactly translated
    ordered validity;
  - `Endpoint.orderedRegionValidity_iff_runs`: exactly inclusion of the runs of
    the compiled code in every test model at every valuation;
  - `Endpoint.orderedRegionValidity_iff_leaves`: exactly refinement of the
    computed keyed normal forms at every canonical context leaf;
  - `Code.endpoint_orderedRegionValidity_iff_refine`: the same for written
    structured code (`Code.endpoint`, compiled by its own `toLetCase`).

**Restrictions.** Endpoints are outward, single-exit (`[A]`) and acyclic;
the purity test is `TEff.pure` (pure generators and the test are value maps);
there are no equations between generators.

**Remaining native obligation.** There is no native **syntactic** λSSA
refinement here: an ordered analogue of the captured replay closure
`ReplayEqv` (whose derivations would replay to `Refinement` of the compiled
LetCase, and conversely) is not established. The iffs above relate the
native *semantic* order to *translated* LetCase refinement.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open LambdaSSA.Semantics.Categorical (denoteRegion)
open LetIter.Semantics.Categorical (TypeModel InstructionModel)
open LetIter.Semantics.Categorical.Ordered (Laws OrderedLocallySmallValidity)
open LetCase.Structural.Reply (Γ₀)
open Silmaril.Semantics.NondeterministicTrace (Tagged)

section Model

variable {α Φ : Type} [HasTy Φ (Ty α)]
  {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J] (M : TypeModel (Ty α) V) [InstructionModel J M Φ]
  [∀ X Y : C, Preorder (X ⟶ Y)]

/-- **In one ordered model, native endpoint order is compiled order.** -/
theorem Endpoint.denote_le_iff_code (laws : Laws C) {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α}
    (p q : Endpoint Φ β A) (c d : Code Φ β A) (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region) :
    denoteRegion J M p.typed ≤ denoteRegion J M q.typed ↔
      LetCase.Semantics.Categorical.denote J M c.toLetCase.2 ≤
        LetCase.Semantics.Categorical.denote J M d.toLetCase.2 :=
  denote_le_iff_code_proof J M laws p q c d hc hd

end Model

section Bridge

variable {α Φ : Type} [HasTy Φ (Ty α)] {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α}

/-- **Soundness.** Ordered validity of compiled exact code gives native
ordered validity of the written endpoints. -/
theorem Endpoint.orderedRegionValidity_of_code {ε : Type} [HasEff Φ ε] {pe : ε}
    {R : LetIter.LocallyNameless.TypedRelation Empty Φ (Ty α)}
    (p q : Endpoint Φ β A) (c d : Code Φ β A) (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region)
    (h : OrderedLocallySmallValidity pe R (Morphism.CaseIter.derivation c.toLetCase.2)
      (Morphism.CaseIter.derivation d.toLetCase.2)) :
    Morphism.SSAIter.OrderedRegionValidity pe R (L := fun _ : Fin 1 => A) p.typed q.typed :=
  orderedRegionValidity_of_code_proof p q c d hc hd h

end Bridge

section TSig

open LetCase.Structural.Finite.Stop.PureAtom (CVal)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)] {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "Q" => LetCase.Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))
local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-- **Native ordered validity is translated refinement** of the compiled code,
at any input context. -/
theorem Endpoint.orderedRegionValidity_iff_refine (p q : Endpoint Σ' β A) (c d : Code Σ' β A)
    (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region) :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R (L := fun _ : Fin 1 => A) p.typed q.typed ↔
      LetCase.LocallyNameless.Refinement TEff.pure Γ₀ Q β c.toLetCase.1 d.toLetCase.1 A :=
  ⟨fun h => (kctx_iff_runs c.toLetCase.2 d.toLetCase.2).mpr
      (runs_of_orderedRegionValidity_proof p q c d hc hd h),
    fun h => p.orderedRegionValidity_of_code q c d hc hd
      ((kctx_iff_valid c.toLetCase.2 d.toLetCase.2).mp h)⟩

/-- **Native ordered validity is translated ordered validity.** -/
theorem Endpoint.orderedRegionValidity_iff_compiledValid (p q : Endpoint Σ' β A) (c d : Code Σ' β A)
    (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region) :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R (L := fun _ : Fin 1 => A) p.typed q.typed ↔
      OrderedLocallySmallValidity TEff.pure R (Morphism.CaseIter.derivation c.toLetCase.2)
        (Morphism.CaseIter.derivation d.toLetCase.2) :=
  (p.orderedRegionValidity_iff_refine q c d hc hd).trans (kctx_iff_valid c.toLetCase.2 d.toLetCase.2)

/-- **Native ordered validity is inclusion of the compiled runs** in every
test model at every valuation. -/
theorem Endpoint.orderedRegionValidity_iff_runs (p q : Endpoint Σ' β A) (c d : Code Σ' β A)
    (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region) :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R (L := fun _ : Fin 1 => A) p.typed q.typed ↔
      ∀ (δ : LetCase.Structural.Finite.Stop.PureAtom.Code Σ' → Bool)
        (ρ : Silmaril.Isotope.Semantics.BoundEnv (CVal α Σ') β),
        Tagged.outcomes (trun δ c.toLetCase.2 ρ) ⊆ Tagged.outcomes (trun δ d.toLetCase.2 ρ) :=
  (p.orderedRegionValidity_iff_refine q c d hc hd).trans (kctx_iff_runs c.toLetCase.2 d.toLetCase.2)

/-- **Native ordered validity is refinement of the computed keyed normal
forms** at every canonical context leaf. -/
theorem Endpoint.orderedRegionValidity_iff_leaves (p q : Endpoint Σ' β A) (c d : Code Σ' β A)
    (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region) :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R (L := fun _ : Fin 1 => A) p.typed q.typed ↔
      ∀ cs : CShape β, LetCase.LocallyNameless.Refinement TEff.pure Γ₀ Q (CShape.flat cs).2
        (KTree.knorm c.toLetCase.2 (CShape.assign cs)).term
        (KTree.knorm d.toLetCase.2 (CShape.assign cs)).term A :=
  (p.orderedRegionValidity_iff_refine q c d hc hd).trans
    (kctx_iff_leaves c.toLetCase.2 d.toLetCase.2)

/-- Written structured code: native ordered validity of its endpoints is
translated refinement of its own LetCase translation. -/
theorem Code.endpoint_orderedRegionValidity_iff_refine (c d : Code Σ' β A) :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R (L := fun _ : Fin 1 => A) c.endpoint.typed
        d.endpoint.typed ↔
      LetCase.LocallyNameless.Refinement TEff.pure Γ₀ Q β c.toLetCase.1 d.toLetCase.1 A :=
  c.endpoint.orderedRegionValidity_iff_refine d.endpoint c d rfl rfl

end TSig

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
