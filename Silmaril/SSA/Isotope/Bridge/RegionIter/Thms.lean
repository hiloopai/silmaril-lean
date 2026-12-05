module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.LocallySmallValidity.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.RegionIter.Validity

/-! # The native region compiler preserves structural region denotations

`SSAIter.encodeRegion` (already on main, with typing and operational
preservation in `Raw`) compiles every scoped native λSSA region to one
LetIter term. Its jumps are tagged into `sumTy L`. Every CFG binder, nested
anywhere (in `let`/`case` arms, in entries, in blocks), becomes its own
dispatcher loop, and the exits of an inner loop are re-emitted outward.

**Per model.** `encodeRegion_denotes`: for every exactly typed native region
`hr : Region.HasType β.toList r (List.ofFn L)` (full syntax: `br`, `case`,
`let₁`, `let₂`, `cfg` with any number of blocks, including zero, and nested
CFGs), the compiled program has a derivation `d` whose arrow, after
`contextMap` and decoded by `decSum`, is a structural denotation
(`RegionDenotes`) of the original region. The model is a strong Elgot
Freyd model with a central unit and a central transported diagonal at every
object. No `RegionTypingCoherent` is assumed. The proof is by induction
over the region:
- `readback`: native expressions read back to LetCase (`CaseSSA.ofScoped`),
  then use `operandDenotes`;
- `EmitSound`: soundness of the two emitters (`inject_sound`, `emitCFG_sound`);
- each CFG binder (`cfg_denotes`, `cfgZero_denotes` in the proofs) generalizes
  the flat-graph assembly of #7668/#7686 to arbitrary compiled block code;
- `reemit`: inner exits are re-dispatched outward.

**Consequences.**
- `denoteRegion_encodeRegion`: with `RegionTypingCoherent` and LetIter
  typing coherence, `denoteRegion` is that transported arrow, for any
  derivation of the compiled term.
- `transport_cancel_sum`: `contextMap` and `decSum` cancel.
- `encodeRegion_regionValidity_iff_coherentValidity` (any `TypeFormers τ`):
  native region validity in the `RegionTypingCoherent` repaired class is
  validity of the compiled programs in that class.
- `encodeRegion_regionValidity_iff_valid` and
  `encodeRegion_regionValidity_iff_iterAbortEquiv` (free codes `Ty α`):
  two native regions have equal `denoteRegion` in every repaired-class model
  exactly when their compiled programs are valid, equivalently LetIter
  abort-equivalent at `sumTy L`.

**Not covered.** Non-free `TypeFormers τ` outside `RegionTypingCoherent`
models (see `RepairedCoherentValidity`), and operational adequacy.
-/

public section

namespace Silmaril.Isotope.Morphism.SSAIter

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open SSA.FiniteSum (sumTy append)
open LambdaSSA.Semantics.Categorical (labelObj labelInject ctxObj RegionDenotes RegionTypingCoherent denoteRegion)
open LetIter.Semantics.Categorical (TypeModel InstructionModel denote envObj)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open LambdaSSA.Acyclic (contextMap)
open LambdaSSA.Acyclic.FlatLetCase (RepairedRegionValidity RepairedCoherentValidity)
open LetIter.Semantics.Categorical.Syntactic (RepairedLocallySmallValidity)

universe u v w h k

section Value

variable {τ : Type u} [TypeFormers τ]
  {V : Type v} [Category.{h} V] [CartesianMonoidalCategory V] [HasFiniteCoproducts V] (M : TypeModel τ V)

theorem injVal_decSum {n : Nat} (L : Fin n → τ) (i : Fin n) :
    injVal M L i ≫ decSum M L = labelInject M i.val (SSA.FiniteSum.at_ofFn L i) :=
  SumProofs.injVal_decSum M L i

theorem decSum_encSum {n : Nat} (L : Fin n → τ) : decSum M L ≫ encSum M L = 𝟙 _ :=
  SumProofs.decSum_encSum M L

theorem encSum_decSum {n : Nat} (L : Fin n → τ) : encSum M L ≫ decSum M L = 𝟙 _ :=
  SumProofs.encSum_decSum M L

end Value

section Model

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ]
  {V : Type v} {C : Type w} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

/-- The top-level emitter `inject` is sound for `decSum`. -/
theorem inject_sound {labels : Nat} (L : Fin labels → τ) :
    EmitSound (Φ := Φ) J M L (sumTy L) (fun i a => inject i a) (decSum M L) :=
  RegionProofs.inject_sound J M L

/-- The CFG emitter `emitCFG` is sound for `decCFG`. -/
theorem emitCFG_sound {blocks exits : Nat} (R : Fin blocks → τ) (L : Fin exits → τ) :
    EmitSound (Φ := Φ) J M (append R L) (Silmaril.coprod (sumTy L) (sumTy R))
      (emitCFG (blocks := blocks) (exits := exits)) (decCFG M R L) :=
  RegionProofs.emitCFG_sound J M R L

/-- **Every typed native region, for any sound emitter.** -/
theorem encodeRegionWith_denotes [FreydCategory.CentralUnit J]
    (central : ∀ X : V, PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv))
    (r : LambdaSSA.Region Φ) {labels n : Nat} (hs : r.Scoped labels n) {L : Fin labels → τ} {O : τ}
    {emit : {n : Nat} → Fin labels → ITm Empty Φ n → ITm Empty Φ n}
    {dec : M.obj O ⟶ labelObj M (List.ofFn L)} (hemit : EmitSound J M L O emit dec)
    {β : BoundCtx τ n} (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L)) :
    ∃ d : IDer Φ (Ctx.nil : Ctx Empty τ) β (encodeRegionWith emit r hs) O,
      RegionDenotes J M hr (J.map (contextMap M β) ≫ denote J M d ≫ J.map dec) :=
  RegionProofs.encodeRegionWith_denotes J M central r hs hemit hr

/-- **The native region compiler preserves `RegionDenotes`.** -/
theorem encodeRegion_denotes [FreydCategory.CentralUnit J]
    (central : ∀ X : V, PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv))
    {r : LambdaSSA.Region Φ} {labels n : Nat} (hs : r.Scoped labels n) {L : Fin labels → τ}
    {β : BoundCtx τ n} (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L)) :
    ∃ d : IDer Φ (Ctx.nil : Ctx Empty τ) β (encodeRegion r hs) (sumTy L),
      RegionDenotes J M hr (J.map (contextMap M β) ≫ denote J M d ≫ J.map (decSum M L)) :=
  encodeRegion_denotes_proof J M central hs hr

theorem denoteRegion_encodeRegion [FreydCategory.CentralUnit J] [RegionTypingCoherent (Φ := Φ) J M]
    (central : ∀ X : V, PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv))
    (coh : LetIter.Semantics.Categorical.TypingCoherent (ν := Empty) J M Φ)
    {r : LambdaSSA.Region Φ} {labels n : Nat} (hs : r.Scoped labels n) {L : Fin labels → τ}
    {β : BoundCtx τ n} (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L))
    (d : IDer Φ (Ctx.nil : Ctx Empty τ) β (encodeRegion r hs) (sumTy L)) :
    denoteRegion J M hr = J.map (contextMap M β) ≫ denote J M d ≫ J.map (decSum M L) :=
  denoteRegion_encodeRegion_proof J M central coh hs hr d

omit [SymmetricCategory V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  [StrongElgotFreydCategory J] [InstructionModel J M Φ] [HasTy Φ τ] in
theorem transport_cancel_sum {c : Nat} {β : BoundCtx τ c} {n : Nat} {L : Fin n → τ}
    {x y : J.obj (envObj M (Ctx.nil : Ctx Empty τ) β) ⟶ J.obj (M.obj (sumTy L))} :
    J.map (contextMap M β) ≫ x ≫ J.map (decSum M L) =
        J.map (contextMap M β) ≫ y ≫ J.map (decSum M L) ↔ x = y :=
  transport_cancel_sum_proof J M

end Model

section Classes

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {r r' : LambdaSSA.Region Φ} {labels n : Nat} {L : Fin labels → τ} {β : BoundCtx τ n}

/-- Compiled programs of typed native regions are typed. -/
theorem encodeRegion_derivation (hs : r.Scoped labels n)
    (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L)) :
    Nonempty (IDer Φ (Ctx.nil : Ctx Empty τ) β (encodeRegion r hs) (sumTy L)) :=
  LetIter.LocallyNameless.Derivation.ofHasType (encodeRegion_hasType hs hr)

/-- Over any `TypeFormers τ`, native validity of two typed regions in the
region-coherent repaired class is validity of their compiled programs. -/
theorem encodeRegion_regionValidity_iff_coherentValidity (hs : r.Scoped labels n) (hs' : r'.Scoped labels n)
    (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L))
    (hr' : LambdaSSA.Region.HasType β.toList r' (List.ofFn L))
    (da : IDer Φ (Ctx.nil : Ctx Empty τ) β (encodeRegion r hs) (sumTy L))
    (db : IDer Φ (Ctx.nil : Ctx Empty τ) β (encodeRegion r' hs') (sumTy L)) :
    RepairedRegionValidity pe hr hr' ↔ RepairedCoherentValidity pe da db :=
  encodeRegion_regionValidity_iff_proof pe hs hs' hr hr' da db

end Classes

section FreeCodes

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε)
  {r r' : LambdaSSA.Region Φ} {labels n : Nat} {L : Fin labels → Ty α} {β : BoundCtx (Ty α) n}

/-- **Full native syntax over free type codes.** Two typed native regions have
equal `denoteRegion` in every repaired-class model exactly when their
compiled programs are valid. -/
theorem encodeRegion_regionValidity_iff_valid (hs : r.Scoped labels n) (hs' : r'.Scoped labels n)
    (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L))
    (hr' : LambdaSSA.Region.HasType β.toList r' (List.ofFn L))
    (da : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β (encodeRegion r hs) (sumTy L))
    (db : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β (encodeRegion r' hs') (sumTy L)) :
    RepairedRegionValidity pe hr hr' ↔ RepairedLocallySmallValidity pe da db :=
  (encodeRegion_regionValidity_iff_coherentValidity pe hs hs' hr hr' da db).trans
    (LambdaSSA.Acyclic.FlatLetCase.repairedCoherentValidity_iff_valid pe da db)

/-- Over free type codes, native region validity is LetIter abort
equivalence of the compiled programs. -/
theorem encodeRegion_regionValidity_iff_iterAbortEquiv (hs : r.Scoped labels n) (hs' : r'.Scoped labels n)
    (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L))
    (hr' : LambdaSSA.Region.HasType β.toList r' (List.ofFn L)) :
    RepairedRegionValidity pe hr hr' ↔
      LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β (encodeRegion r hs)
        (encodeRegion r' hs') (sumTy L) := by
  obtain ⟨da⟩ := encodeRegion_derivation hs hr
  obtain ⟨db⟩ := encodeRegion_derivation hs' hr'
  exact (encodeRegion_regionValidity_iff_valid pe hs hs' hr hr' da db).trans
    (LetIter.Semantics.Categorical.Syntactic.abortEquiv_iff_repairedLocallySmallValidity pe da db).symm

end FreeCodes

end Silmaril.Isotope.Morphism.SSAIter
