module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Unfold.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.LocallySmallValidity.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity

/-! # Native region validity of compiled flat graphs: both directions

`Witness.graphD` compiles a typed finite flat graph `g` to one LetIter loop.
This module relates equality of the compiled loops to equality of the
original λSSA `.cfg` regions `g.erase`, in both directions. Graphs may have
different block counts, including zero blocks.

**Zero blocks (`cfgZero`).** `Witness.graphD_denotes_zero`: with no blocks the
structural region rule is `cfgZero` (the region is its entry), not `cfg`. The
compiled program still has the shape `case entry (exit ↦ exit) (state ↦ loop)`,
but its loop branch starts from the empty packed state, so the transported
arrow is still the region's arrow. `Witness.graphD_denotes_any` combines this
with `Witness.graphD_denotes` (#7668) for every block count.

**Per model.** `transport_cancel`: the context comparison `contextMap` and the
exit decoder `unpackLabel` are invertible, so they cancel. Hence:
- `Witness.denoteRegion_eq_iff`: in a `RegionTypingCoherent` model with a
  central context diagonal, `denoteRegion` of the original regions agree
  exactly when the compiled loops have equal `denote`.
- Without `RegionTypingCoherent`, on the structural graph `RegionDenotes`:
  `Witness.denote_eq_of_regionDenotes` (if every pair of structural arrows of
  the two regions agrees, the compiled loops agree) and
  `Witness.regionDenotes_common` (equal compiled loops give a common
  structural arrow).

**Model classes.**
- `Witness.regionValidity_iff_coherentValidity` (any `TypeFormers τ`):
  `RepairedRegionValidity` of the original regions is exactly
  `RepairedCoherentValidity` of the compiled loops. Both quantify over the
  repaired class restricted to `RegionTypingCoherent` models.
- `repairedCoherentValidity_iff_valid` (free type codes `Ty α`): the
  restriction is vacuous, because every model is `RegionTypingCoherent`
  (`RegionTypingCoherent.freeCodes`).
- Hence, over `Ty α`: `Witness.regionValidity_iff_valid`,
  `Witness.regionValidity_iff_iterAbortEquiv` (LetIter `AbortEquiv` of
  `graphTm g R` and `graphTm g' R'`) and, with finite unfolding certificates,
  `Witness.regionValidity_iff_abortEquiv` (LetCase `AbortEquiv`).

**Not covered.** For an arbitrary `TypeFormers τ`, the step from
`RepairedCoherentValidity` to `RepairedLocallySmallValidity` is not proved
here. It would follow if the repaired syntactic model used by
`abortEquiv_iff_repairedLocallySmallValidity` were `RegionTypingCoherent`.
Over non-free type codes some models are not `RegionTypingCoherent`
(`Cardinal.not_regionTypingCoherent`). Everything here concerns typed finite
flat graphs (one `.cfg` whose entry and blocks are flat code, no nested
regions) and says nothing about operational semantics.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open LambdaSSA.Region (packedExitType)
open LambdaSSA.Semantics.Categorical (RegionDenotes RegionTypingCoherent denoteRegion unpackLabel ctxObj)
open LetIter.Semantics.Categorical (TypeModel InstructionModel denote envObj)
open LetIter.Semantics.Categorical.Syntactic (RepairedLocallySmallValidity)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

universe u v w h k

section Model

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ]

/-- The typing selected by a witness, for any number of blocks. -/
theorem Witness.typed {blocks exits c : Nat} {g : FiniteCFG Φ blocks exits c} {β : BoundCtx τ c}
    {R : Fin blocks → τ} {D : Fin exits → τ} (w : Witness g β R D) : FiniteCFG.HasType β R D g :=
  ⟨w.entry.toHasType, fun i => (w.block i).toHasType⟩

variable {V : Type v} {C : Type w} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

/-- With no blocks (`cfgZero`) the original region still denotes the
transported compiled program. No centrality is needed. -/
theorem Witness.graphD_denotes_zero [FreydCategory.CentralUnit J] {exits c : Nat}
    {g : FiniteCFG Φ 0 exits c} {β : BoundCtx τ c} {R : Fin 0 → τ} {D : Fin exits → τ}
    (w : Witness g β R D) (hg : Region.HasType β.toList g.erase (List.ofFn D)) :
    RegionDenotes J M hg
      (J.map (contextMap M β) ≫ denote J M w.graphD ≫ J.map (unpackLabel M (List.ofFn D))) :=
  w.graphD_denotes_zero_proof J M hg

/-- The region arrow of the compiled program, for any number of blocks. -/
theorem Witness.graphD_denotes_any [FreydCategory.CentralUnit J] {blocks exits c : Nat}
    {g : FiniteCFG Φ blocks exits c} {β : BoundCtx τ c} {R : Fin blocks → τ} {D : Fin exits → τ}
    (w : Witness g β R D)
    (central : PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate (ctxObj M β.toList)) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) (ctxObj M β.toList) (ctxObj M β.toList)).inv))
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) :
    RegionDenotes J M hg
      (J.map (contextMap M β) ≫ denote J M w.graphD ≫ J.map (unpackLabel M (List.ofFn D))) :=
  w.graphD_denotes_any_proof J M central hg

omit [SymmetricCategory V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  [StrongElgotFreydCategory J] in
/-- The context comparison and the exit decoder cancel. -/
theorem transport_cancel {c : Nat} {β : BoundCtx τ c} {L : LCtx τ}
    {x y : J.obj (envObj M (Ctx.nil : Ctx Empty τ) β) ⟶ J.obj (M.obj (packedExitType L))} :
    J.map (contextMap M β) ≫ x ≫ J.map (unpackLabel M L) =
        J.map (contextMap M β) ≫ y ≫ J.map (unpackLabel M L) ↔ x = y :=
  transport_cancel_proof J M

variable {blocks blocks' exits c : Nat} {g : FiniteCFG Φ blocks exits c} {g' : FiniteCFG Φ blocks' exits c}
  {β : BoundCtx τ c} {R : Fin blocks → τ} {R' : Fin blocks' → τ} {D : Fin exits → τ}

/-- In a `RegionTypingCoherent` model with a central context diagonal, the
original regions have equal `denoteRegion` exactly when the compiled loops
have equal `denote`. -/
theorem Witness.denoteRegion_eq_iff [FreydCategory.CentralUnit J] [RegionTypingCoherent (Φ := Φ) J M]
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (central : PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate (ctxObj M β.toList)) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) (ctxObj M β.toList) (ctxObj M β.toList)).inv))
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D)) :
    denoteRegion J M hg = denoteRegion J M hg' ↔ denote J M w.graphD = denote J M w'.graphD :=
  w.denoteRegion_eq_iff_proof J M w' central hg hg'

/-- Structural converse, in any model: if every structural arrow of the first
region equals every structural arrow of the second, the compiled loops agree. -/
theorem Witness.denote_eq_of_regionDenotes [FreydCategory.CentralUnit J]
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (central : PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate (ctxObj M β.toList)) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) (ctxObj M β.toList) (ctxObj M β.toList)).inv))
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D))
    (agree : ∀ f f', RegionDenotes J M hg f → RegionDenotes J M hg' f' → f = f') :
    denote J M w.graphD = denote J M w'.graphD :=
  w.denote_eq_of_regionDenotes_proof J M w' central hg hg' agree

/-- Structural forward direction, in any model: equal compiled loops give a
common structural arrow of the two original regions. -/
theorem Witness.regionDenotes_common [FreydCategory.CentralUnit J]
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (central : PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate (ctxObj M β.toList)) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) (ctxObj M β.toList) (ctxObj M β.toList)).inv))
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D))
    (e : denote J M w.graphD = denote J M w'.graphD) :
    ∃ f, RegionDenotes J M hg f ∧ RegionDenotes J M hg' f :=
  w.regionDenotes_common_proof J M w' central hg hg' e

end Model

section Classes

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {blocks blocks' exits c : Nat} {g : FiniteCFG Φ blocks exits c} {g' : FiniteCFG Φ blocks' exits c}
  {β : BoundCtx τ c} {R : Fin blocks → τ} {R' : Fin blocks' → τ} {D : Fin exits → τ}

/-- Over any `TypeFormers τ`, native region validity in the coherent repaired
class is validity of the compiled loops in the same class. -/
theorem Witness.regionValidity_iff_coherentValidity (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ RepairedCoherentValidity pe w.graphD w'.graphD :=
  w.regionValidity_iff_proof pe w' hg hg'

theorem RepairedCoherentValidity.of_valid {n : Nat} {β : BoundCtx τ n} {a b : ITm Empty Φ n} {A : τ}
    {da : IDer Φ (Ctx.nil : Ctx Empty τ) β a A} {db : IDer Φ (Ctx.nil : Ctx Empty τ) β b A}
    (h : RepairedLocallySmallValidity pe da db) : RepairedCoherentValidity pe da db := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ _ coh shared pure
  exact h J M coh shared pure

/-- Validity of the compiled loops gives native region validity, for any
block counts (including zero) and any `TypeFormers τ`. -/
theorem Witness.regionValidity_of_valid (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D))
    (h : RepairedLocallySmallValidity pe w.graphD w'.graphD) : RepairedRegionValidity pe hg hg' :=
  (w.regionValidity_iff_coherentValidity pe w' hg hg').2 (RepairedCoherentValidity.of_valid pe h)

end Classes

section FreeCodes

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε)

/-- Over free type codes every model is `RegionTypingCoherent`, so the
restricted class gives the same validity. -/
theorem repairedCoherentValidity_iff_valid {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : ITm Empty Φ n} {A : Ty α}
    (da : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β a A) (db : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β b A) :
    RepairedCoherentValidity pe da db ↔ RepairedLocallySmallValidity pe da db :=
  repairedCoherentValidity_iff_freeCodes_proof pe da db

variable {blocks blocks' exits c : Nat} {g : FiniteCFG Φ blocks exits c} {g' : FiniteCFG Φ blocks' exits c}
  {β : BoundCtx (Ty α) c} {R : Fin blocks → Ty α} {R' : Fin blocks' → Ty α} {D : Fin exits → Ty α}

/-- **Converse, full repaired class.** Over free type codes, the original
regions are valid exactly when the compiled loops are. -/
theorem Witness.regionValidity_iff_valid (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ RepairedLocallySmallValidity pe w.graphD w'.graphD :=
  (w.regionValidity_iff_coherentValidity pe w' hg hg').trans (repairedCoherentValidity_iff_valid pe _ _)

/-- Over free type codes, native region validity is LetIter abort equivalence
of the compiled programs. -/
theorem Witness.regionValidity_iff_iterAbortEquiv (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔
      LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β (graphTm g R) (graphTm g' R')
        (packedExitType (List.ofFn D)) :=
  (w.regionValidity_iff_valid pe w' hg hg').trans
    (LetIter.Semantics.Categorical.Syntactic.abortEquiv_iff_repairedLocallySmallValidity pe _ _).symm

open LetCase.Structural.Finite.Stop.PureAtom (PureInhabited unfold_validAt_iff) in
/-- Over free type codes, with finite unfolding certificates, native region
validity is LetCase abort equivalence of the finite terms. -/
theorem Witness.regionValidity_iff_abortEquiv (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D))
    {t u : LetCase.LocallyNameless.Tm Empty Φ c}
    (dt : LetCase.LocallyNameless.Derivation Φ LetCase.Structural.Reply.Γ₀ β t (packedExitType (List.ofFn D)))
    (du : LetCase.LocallyNameless.Derivation Φ LetCase.Structural.Reply.Γ₀ β u (packedExitType (List.ofFn D)))
    (ua : LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) β (graphTm g R)
      (Morphism.CaseIter.embed t) (packedExitType (List.ofFn D)))
    (ub : LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) β (graphTm g' R')
      (Morphism.CaseIter.embed u) (packedExitType (List.ofFn D))) :
    RepairedRegionValidity pe hg hg' ↔
      LetCase.LocallyNameless.AbortEquiv pe LetCase.Structural.Reply.Γ₀ β t u (packedExitType (List.ofFn D)) :=
  (w.regionValidity_iff_valid pe w' hg hg').trans (unfold_validAt_iff hpi w.graphD w'.graphD dt du ua ub)

end FreeCodes

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
