module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Paired

/-! # Ordered compiled validity from paired-state simulations

#8415 derives ordered compiled validity from the literal lockstep check
`RTLRefines`. That check rejects harmless syntactic differences: different
block labels or order, extra pure forwarding inside a row, other layouts.
Here the lockstep pairing is replaced by a **paired witness checked up to
compiled equality**.

**The paired step** (`orderedRegionValidity_lo_hi'`). A region `G` over
related label pairs (`LePair le`), read at the lower labels, is ordered below
the same region read at the upper labels. This is #8415's
`refine_lo_hi'` plus `denoteRegion_le_of_refinement`, without any source
table.

**Composition.**
- `orderedRegionValidity_trans'`: ordered validity is transitive.
- `orderedRegionValidity_of_repaired'`: repaired region validity on either
  side composes with it. Over free type codes every ordered model is
  region-coherent, so repaired validity applies model by model.

**The paired-simulation theorems.**
- `orderedRegionValidity_of_paired'`: if `r` is repaired-valid against the
  lower reading of `G`, and the upper reading against `r'`, then `r` is
  ordered below `r'`.
- `orderedRegionValidity_of_pairedTable'`: the same with a source table `PQ`
  over related label pairs. Its two readings are compiled
  (`compile_mapOp_erase'`). The repaired-validity premises may come from the
  existing equality converse, i.e. from equal actual observations
  (`SilentExitSource.compiledRegionValidity_iff_choiceObs`).

**The choice interface** (`choiceObs_irrelevant'`). Over a fully visible
signature the choice function is never consulted. Every call is a visible
request, and the weak observations range over every reply at every request
(`TObs.step`). So repeated identical requests are answered independently, and
no assumption about history-dependent choices is needed.

**Remaining for observation-order completeness.** These theorems take the
paired witness `PQ` and the two equalities as inputs. Constructing `PQ` from
`ObsLe` alone is not done. On the typed one-visible-request fragment the
remaining obligation is a finite reachable paired-state graph whose states
are pairs of block states related by observation inclusion. For each pair,
one would have to prove that inclusion forces:
- the same operand and exit payload;
- related labels;
- related successor pairs for every reply.

Its two readings would then have to be shown equal to the sides, e.g. by
the existing equality converse.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open Morphism.SSAIter (OrderedRegionValidity)
open LambdaSSA.Acyclic.FlatLetCase (RepairedRegionValidity)
open LetCase.Structural.Finite.Stop.PureAtom (Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom)

section Region

variable {α F ε : Type} [HasTy F (Ty α)] [HasEff F ε] {pe : ε} {le : F → F → Bool}

/-- **The paired step, at regions.** -/
theorem orderedRegionValidity_lo_hi' (hsig : LabelSig (α := α) le) (G : LambdaSSA.Region (LePair le))
    {labels n : Nat} {L : Fin labels → Ty α} {β : BoundCtx (Ty α) n}
    (hlo : LambdaSSA.Region.HasType β.toList (G.mapInstr LePair.lo) (List.ofFn L))
    (hhi : LambdaSSA.Region.HasType β.toList (G.mapInstr LePair.hi) (List.ofFn L)) :
    OrderedRegionValidity pe (labelRel le) hlo hhi :=
  orderedRegionValidity_lo_hi hsig G hlo hhi

/-- **Ordered validity is transitive.** -/
theorem orderedRegionValidity_trans' {R : LetIter.LocallyNameless.TypedRelation Empty F (Ty α)}
    {r₁ r₂ r₃ : LambdaSSA.Region F} {labels n : Nat} {L : Fin labels → Ty α} {β : BoundCtx (Ty α) n}
    {h₁ : LambdaSSA.Region.HasType β.toList r₁ (List.ofFn L)} {h₂ : LambdaSSA.Region.HasType β.toList r₂ (List.ofFn L)}
    {h₃ : LambdaSSA.Region.HasType β.toList r₃ (List.ofFn L)}
    (a : OrderedRegionValidity pe R h₁ h₂) (b : OrderedRegionValidity pe R h₂ h₃) :
    OrderedRegionValidity pe R h₁ h₃ :=
  orderedRegionValidity_trans a b

/-- **Repaired validity composes with ordered validity.** -/
theorem orderedRegionValidity_of_repaired' {R : LetIter.LocallyNameless.TypedRelation Empty F (Ty α)}
    {r₁ r₂ r₃ r₄ : LambdaSSA.Region F} {labels n : Nat} {L : Fin labels → Ty α} {β : BoundCtx (Ty α) n}
    {h₁ : LambdaSSA.Region.HasType β.toList r₁ (List.ofFn L)} {h₂ : LambdaSSA.Region.HasType β.toList r₂ (List.ofFn L)}
    {h₃ : LambdaSSA.Region.HasType β.toList r₃ (List.ofFn L)} {h₄ : LambdaSSA.Region.HasType β.toList r₄ (List.ofFn L)}
    (e₁ : RepairedRegionValidity pe h₁ h₂) (o : OrderedRegionValidity pe R h₂ h₃)
    (e₂ : RepairedRegionValidity pe h₃ h₄) : OrderedRegionValidity pe R h₁ h₄ :=
  orderedRegionValidity_of_repaired e₁ o e₂

/-- **Ordered validity from a paired-state simulation.** -/
theorem orderedRegionValidity_of_paired' (hsig : LabelSig (α := α) le) {r r' rlo rhi : LambdaSSA.Region F}
    (G : LambdaSSA.Region (LePair le)) (elo : rlo = G.mapInstr LePair.lo) (ehi : rhi = G.mapInstr LePair.hi)
    {labels n : Nat} {L : Fin labels → Ty α} {β : BoundCtx (Ty α) n}
    {hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L)} {hr' : LambdaSSA.Region.HasType β.toList r' (List.ofFn L)}
    {hlo : LambdaSSA.Region.HasType β.toList rlo (List.ofFn L)}
    {hhi : LambdaSSA.Region.HasType β.toList rhi (List.ofFn L)}
    (e₁ : RepairedRegionValidity pe hr hlo) (e₂ : RepairedRegionValidity pe hhi hr') :
    OrderedRegionValidity pe (labelRel le) hr hr' :=
  @orderedRegionValidity_of_paired α F ε _ _ pe le hsig _ _ _ _ G elo ehi _ _ L β hr hr' hlo hhi e₁ e₂

end Region

variable {α F ε : Type} [HasTy F (Ty α)] [HasEff F ε] {pe : ε} {le : F → F → Bool}
  {V K : Type 1} [DecidableEq V] [DecidableEq K]

/-- **Ordered validity from a paired table.** -/
theorem orderedRegionValidity_of_pairedTable' (hsig : LabelSig (α := α) le) {P Q : CFG V K F}
    (PQ : CFG V K (LePair le)) {exits : List K} {n : Nat} {captures : Fin n → V}
    {gP : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile P).blocks.length exits.length n}
    {gQ : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile Q).blocks.length exits.length n}
    {gL : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile (PQ.mapOp LePair.lo)).blocks.length exits.length n}
    {gH : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile (PQ.mapOp LePair.hi)).blocks.length exits.length n}
    (accL : compile (PQ.mapOp LePair.lo) exits captures = some gL)
    (accH : compile (PQ.mapOp LePair.hi) exits captures = some gH)
    {L : Fin exits.length → Ty α} {β : BoundCtx (Ty α) n}
    {hP : LambdaSSA.Region.HasType β.toList gP.erase (List.ofFn L)}
    {hQ : LambdaSSA.Region.HasType β.toList gQ.erase (List.ofFn L)}
    {hL : LambdaSSA.Region.HasType β.toList gL.erase (List.ofFn L)}
    {hH : LambdaSSA.Region.HasType β.toList gH.erase (List.ofFn L)}
    (e₁ : RepairedRegionValidity pe hP hL) (e₂ : RepairedRegionValidity pe hH hQ) :
    OrderedRegionValidity pe (labelRel le) hP hQ :=
  @orderedRegionValidity_of_pairedTable α F ε _ _ pe le V K _ _ hsig P Q PQ exits n captures gP gQ gL gH accL accH
    L β hP hQ hL hH e₁ e₂

/-- **The choice is never consulted** over a fully visible signature. -/
theorem choiceObs_irrelevant' (hvis : ∀ f : F, ¬ IsPure pe f) (ch ch' : Choice α F) (G : CFG V K F)
    (exits : List K) (store : V → Value (ULift.{1} (RAtom α F))) (D : Ty α) :
    choiceObs pe ch G exits store D = choiceObs pe ch' G exits store D :=
  choiceObs_irrelevant hvis ch ch' G exits store D

end Silmaril.Isotope.Bridge.NamedFlat
