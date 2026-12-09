module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Thms
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.FreeCodes.Thms

/-! # Proofs: ordered validity from paired-state simulations -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open Morphism.SSAIter (encodeRegion OrderedRegionValidity denoteRegion_le_of_refinement)
open LambdaSSA.Acyclic.FlatLetCase (RepairedRegionValidity)
open LambdaSSA.Semantics.Categorical (RegionTypingCoherent)
open LetIter.LocallyNameless (Refinement)

section Region

variable {α F ε : Type} [HasTy F (Ty α)] [HasEff F ε] {pe : ε} {le : F → F → Bool}

theorem encodeRegion_congr' {Φ : Type} {r r' : LambdaSSA.Region Φ} {labels n : Nat} (e : r = r')
    (hs : r.Scoped labels n) (hs' : r'.Scoped labels n) : encodeRegion r hs = encodeRegion r' hs' := by
  subst e
  rfl

/-- **The paired step, at regions**: reading a region over related label
pairs at the lower labels is ordered below reading it at the upper labels. -/
theorem orderedRegionValidity_lo_hi (hsig : LabelSig (α := α) le) (G : LambdaSSA.Region (LePair le))
    {labels n : Nat} {L : Fin labels → Ty α} {β : BoundCtx (Ty α) n}
    (hlo : LambdaSSA.Region.HasType β.toList (G.mapInstr LePair.lo) (List.ofFn L))
    (hhi : LambdaSSA.Region.HasType β.toList (G.mapInstr LePair.hi) (List.ofFn L)) :
    OrderedRegionValidity pe (labelRel le) hlo hhi := by
  have hslo : (G.mapInstr LePair.lo).Scoped labels n := by simpa using hlo.scoped
  have hshi : (G.mapInstr LePair.hi).Scoped labels n := by simpa using hhi.scoped
  have hsG : G.Scoped labels n := (region_scoped_mapInstr' LePair.lo _ _ _).mp hslo
  have e₁ : encodeRegion (G.mapInstr LePair.lo) hslo = (encodeRegion G hsG).mapInstr LePair.lo :=
    (Institution.Acyclic.Native.encodeRegion_mapInstr LePair.lo hsG _).symm
  have e₂ : encodeRegion (G.mapInstr LePair.hi) hshi = (encodeRegion G hsG).mapInstr LePair.hi :=
    (Institution.Acyclic.Native.encodeRegion_mapInstr LePair.hi hsG _).symm
  have href : Refinement pe (Ctx.nil : Ctx Empty (Ty α)) (labelRel le) β (encodeRegion _ hslo)
      (encodeRegion _ hshi) (SSA.FiniteSum.sumTy L) := by
    rw [e₁, e₂]
    exact refine_lo_hi' hsig _ (e₁ ▸ Morphism.SSAIter.encodeRegion_hasType hslo hlo)
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord laws coh shared pureI sound
  exact denoteRegion_le_of_refinement J laws M coh shared pureI sound hslo hshi hlo hhi href

/-- **Ordered validity is transitive.** -/
theorem orderedRegionValidity_trans {R : LetIter.LocallyNameless.TypedRelation Empty F (Ty α)}
    {r₁ r₂ r₃ : LambdaSSA.Region F} {labels n : Nat} {L : Fin labels → Ty α} {β : BoundCtx (Ty α) n}
    {h₁ : LambdaSSA.Region.HasType β.toList r₁ (List.ofFn L)} {h₂ : LambdaSSA.Region.HasType β.toList r₂ (List.ofFn L)}
    {h₃ : LambdaSSA.Region.HasType β.toList r₃ (List.ofFn L)}
    (a : OrderedRegionValidity pe R h₁ h₂) (b : OrderedRegionValidity pe R h₂ h₃) :
    OrderedRegionValidity pe R h₁ h₃ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord laws coh shared pureI sound
  let _ := ord
  exact le_trans (a J M ord laws coh shared pureI sound) (b J M ord laws coh shared pureI sound)

/-- **Repaired validity composes with ordered validity**, on both sides. -/
theorem orderedRegionValidity_of_repaired {R : LetIter.LocallyNameless.TypedRelation Empty F (Ty α)}
    {r₁ r₂ r₃ r₄ : LambdaSSA.Region F} {labels n : Nat} {L : Fin labels → Ty α} {β : BoundCtx (Ty α) n}
    {h₁ : LambdaSSA.Region.HasType β.toList r₁ (List.ofFn L)} {h₂ : LambdaSSA.Region.HasType β.toList r₂ (List.ofFn L)}
    {h₃ : LambdaSSA.Region.HasType β.toList r₃ (List.ofFn L)} {h₄ : LambdaSSA.Region.HasType β.toList r₄ (List.ofFn L)}
    (e₁ : RepairedRegionValidity pe h₁ h₂) (o : OrderedRegionValidity pe R h₂ h₃)
    (e₂ : RepairedRegionValidity pe h₃ h₄) : OrderedRegionValidity pe R h₁ h₄ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord laws coh shared pureI sound
  let _ := ord
  have : RegionTypingCoherent (Φ := F) J M := LambdaSSA.Semantics.Categorical.RegionTypingCoherent.freeCodes J M
  rw [e₁ J M coh shared pureI, ← e₂ J M coh shared pureI]
  exact o J M ord laws coh shared pureI sound

/-- **Ordered validity from a paired-state simulation.** If `r` is
repaired-valid against the lower reading of a region `G` over related label
pairs, and the upper reading against `r'`, then `r` is ordered below `r'`. -/
theorem orderedRegionValidity_of_paired (hsig : LabelSig (α := α) le) {r r' rlo rhi : LambdaSSA.Region F}
    (G : LambdaSSA.Region (LePair le)) (elo : rlo = G.mapInstr LePair.lo) (ehi : rhi = G.mapInstr LePair.hi)
    {labels n : Nat} {L : Fin labels → Ty α} {β : BoundCtx (Ty α) n}
    {hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L)} {hr' : LambdaSSA.Region.HasType β.toList r' (List.ofFn L)}
    {hlo : LambdaSSA.Region.HasType β.toList rlo (List.ofFn L)}
    {hhi : LambdaSSA.Region.HasType β.toList rhi (List.ofFn L)}
    (e₁ : RepairedRegionValidity pe hr hlo) (e₂ : RepairedRegionValidity pe hhi hr') :
    OrderedRegionValidity pe (labelRel le) hr hr' := by
  subst elo ehi
  exact orderedRegionValidity_of_repaired e₁ (orderedRegionValidity_lo_hi hsig G hlo hhi) e₂

end Region

section Table

variable {α F ε : Type} [HasTy F (Ty α)] [HasEff F ε] {pe : ε} {le : F → F → Bool}
  {V K : Type 1} [DecidableEq V] [DecidableEq K]

/-- **Ordered validity from a paired table.** A table `PQ` over related
label pairs whose lower reading is repaired-valid against `P` and whose upper
reading is repaired-valid against `Q`, all compiled and typed, puts `P`
below `Q`. -/
theorem orderedRegionValidity_of_pairedTable (hsig : LabelSig (α := α) le) {P Q : CFG V K F}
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
    OrderedRegionValidity pe (labelRel le) hP hQ := by
  have eL := compile_mapOp_erase' LePair.lo PQ exits captures
  have eH := compile_mapOp_erase' LePair.hi PQ exits captures
  rw [accL] at eL
  rw [accH] at eH
  cases hc : compile PQ exits captures with
  | none =>
    rw [hc] at eL
    simp at eL
  | some G =>
    rw [hc] at eL eH
    simp only [Option.map_some, Option.some.injEq] at eL eH
    exact @orderedRegionValidity_of_paired α F ε _ _ pe le hsig _ _ _ _ G.erase eL eH _ _ L β hP hQ hL hH e₁ e₂

end Table

section Choice

open LetCase.Structural.Finite.Stop.PureAtom (Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive)

variable {α F ε : Type} [HasTy F (Ty α)] [HasEff F ε] {pe : ε} {V K : Type 1} [DecidableEq V] [DecidableEq K]

/-- **Over a fully visible signature the choice is never consulted**: every
call is a visible request, answered by any reply. -/
theorem choicePrimitive_irrelevant (hvis : ∀ f : F, ¬ IsPure pe f) (ch ch' : Choice α F) :
    choicePrimitive pe ch = choicePrimitive pe ch' := by
  funext f x
  simp [choicePrimitive, hvis]

theorem choiceObs_irrelevant (hvis : ∀ f : F, ¬ IsPure pe f) (ch ch' : Choice α F) (G : CFG V K F) (exits : List K)
    (store : V → Value (ULift.{1} (RAtom α F))) (D : Ty α) :
    choiceObs pe ch G exits store D = choiceObs pe ch' G exits store D := by
  unfold choiceObs choiceRun
  rw [choicePrimitive_irrelevant hvis ch ch']

end Choice

end Silmaril.Isotope.Bridge.NamedFlat
