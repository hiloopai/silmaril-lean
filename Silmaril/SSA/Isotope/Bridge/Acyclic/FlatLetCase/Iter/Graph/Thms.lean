module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph

/-! # A cyclic flat graph is one LetIter loop, on the original region arrow

`Witness.graphD_denotes`: for every typed finite flat graph `g` with
`n + 1` blocks (back edges, self loops and captured variables allowed;
no ranking or reachability check), the structural λSSA denotation of the
original region `g.erase` includes the arrow

`contextMap ≫ denote (Witness.graphD w) ≫ unpackLabel`,

the LetIter denotation of the compiled program
`case (entry) (exit ↦ exit) (state ↦ iter state (dispatch))`, after the
context comparison and before decoding the packed exit into the original
ordered exit coproduct. `Witness.denoteRegion_graphD` is the same equation
for the chosen `denoteRegion`, under `RegionTypingCoherent`.

Model assumptions: a strong Elgot Freyd model, `[FreydCategory.CentralUnit J]`,
and centrality of the transported diagonal of the captured context
`ctxObj M β.toList` (`central`), as in `contextualLoop_uniformity_of_diagonal`.
No simulation hypothesis is assumed and neither loop is unfolded. The proof
shows that the compiled loop and the native dispatcher are related by a pure
state map (`snd ≫ packLabel`). It checks the uniformity square block by block
on the collective's restrictions, using the per-block result
`Body.iterD_denotes`.

Not covered: graphs with no blocks (`cfgZero`, where the region is its entry),
and any operational or completeness statement about the loops.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open CategoryTheory CategoryTheory.Limits
open LambdaSSA.Semantics.Categorical (RegionDenotes RegionTypingCoherent denoteRegion unpackLabel ctxObj)
open LetIter.Semantics.Categorical (TypeModel InstructionModel denote)

universe u v w h k

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ]
  {n exits c : Nat} {g : FiniteCFG Φ (n + 1) exits c} {β : BoundCtx τ c}
  {R : Fin (n + 1) → τ} {D : Fin exits → τ}

theorem Witness.hasType (w : Witness g β R D) : FiniteCFG.HasType β R D g :=
  ⟨w.entry.toHasType, fun i => (w.block i).toHasType⟩

variable {V : Type v} {C : Type w} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J] (M : TypeModel τ V) [InstructionModel J M Φ]

theorem Witness.graphD_denotes (w : Witness g β R D)
    (central : PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate (ctxObj M β.toList)) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) (ctxObj M β.toList) (ctxObj M β.toList)).inv)) :
    RegionDenotes J M w.hasType.erase
      (J.map (contextMap M β) ≫ denote J M w.graphD ≫ J.map (unpackLabel M (List.ofFn D))) :=
  w.graphD_denotes_proof J M central

theorem Witness.denoteRegion_graphD [RegionTypingCoherent (Φ := Φ) J M] (w : Witness g β R D)
    (central : PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate (ctxObj M β.toList)) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) (ctxObj M β.toList) (ctxObj M β.toList)).inv)) :
    denoteRegion J M w.hasType.erase =
      J.map (contextMap M β) ≫ denote J M w.graphD ≫ J.map (unpackLabel M (List.ofFn D)) :=
  ((w.graphD_denotes J M central).eq_denote J M).symm

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
