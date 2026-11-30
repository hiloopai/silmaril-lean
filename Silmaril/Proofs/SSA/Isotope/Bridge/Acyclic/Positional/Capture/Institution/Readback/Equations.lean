module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Institution.Readback.Defs
import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Institution.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Institution.Readback.Semantics

public section

namespace Silmaril.Isotope.Institution.Acyclic.Captured

open CategoryTheory CategoryTheory.Limits
open Silmaril.Logic.Institution (Room)
open Morphism (SignatureMap)
open LambdaSSA.Acyclic (FiniteExit)
open LambdaSSA.Acyclic.Positional.Capture.Reverse
open LambdaSSA.Semantics.Categorical (denoteRegion)

universe u v w x y h k

variable {τ υ : Type u} {ε δ : Type w} [TypeFormers τ] [TypeFormers υ]
  {P : InstrSig.WithUniverses.{u, v, w} τ ε} {Q : InstrSig.WithUniverses.{u, v, w} υ δ}
  {d : Nat} {β : BoundCtx τ d} {L : List τ}

theorem exists_rankedFiniteExit_iff_proof (e : FiniteExitEquation P) :
    (∃ p : RankedEquation P, rankedFiniteExit p = e) ↔ FiniteExitRenderable e := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨⟨_, tableProgram_render p.2.1.table p.2.1.checked p.2.1.index p.2.1.entry⟩,
      ⟨_, tableProgram_render p.2.2.table p.2.2.checked p.2.2.index p.2.2.entry⟩⟩
  · obtain ⟨i, a, b⟩ := e
    rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    exact ⟨⟨i, .ofProgram p, .ofProgram q⟩,
      congrArg (fun pair => Sigma.mk i pair) (Prod.ext (p.toTable_render.trans hp)
        (q.toTable_render.trans hq))⟩

theorem finiteExitRenderable_mapSignature_proof
    (g : SignatureMap P.Instr Q.Instr τ υ ε δ) [g.PreservesProducts] [g.PreservesSums]
    {e : FiniteExitEquation P} (he : FiniteExitRenderable e) :
    FiniteExitRenderable (mapFiniteExit g e) := by
  rcases he with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  exact ⟨⟨p.mapSignature g, (p.toFiniteExit_mapSignature g).trans
      (congrArg (FiniteExit.mapSignature g) hp)⟩,
    ⟨q.mapSignature g, (q.toFiniteExit_mapSignature g).trans
      (congrArg (FiniteExit.mapSignature g) hq)⟩⟩

theorem branchEquation_not_renderable_proof (A : τ) :
    ¬ FiniteExitRenderable (branchEquation (P := P) A) := by
  rintro ⟨⟨p, hp⟩, _⟩
  cases hp

variable {V : Type x} {C : Type y} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J]

theorem denote_readbackFiniteExitEntry_proof (K : CoherentRegionModel J P)
    (c : FiniteExit P.Instr L β) :
    denoteRanked J K (readbackFiniteExitEntry c) = K.denoteFiniteExit J c := by
  let _ := K.instructions
  let _ := K.coherent
  let p := readbackFiniteExitEntry c
  change denoteRegion J K.types (p.table.toSSA_hasType p.index p.entry) =
    denoteRegion J K.types c.toSSA_hasType
  rw [← p.table.toFiniteExit_denote J K.types p.checked p.index p.entry]
  change denoteRegion J K.types ((finiteExitProgram c).toTable.toFiniteExit
    (finiteExitProgram c).toTable_checked 0 (finiteExitProgram c).entry).toSSA_hasType = _
  rw [Program.toTable_render]
  exact denote_finiteExitProgram_proof J K.types c

theorem sat_readbackFiniteExit_proof (K : (finiteExitRoom J P).Mod) (e : FiniteExitEquation P) :
    (rankedRoom J P).Sat K (readbackFiniteExit e) ↔ (finiteExitRoom J P).Sat K e := by
  change (denoteRanked J K.fromShrinkHoms.as (readbackFiniteExitEntry e.2.1) =
    denoteRanked J K.fromShrinkHoms.as (readbackFiniteExitEntry e.2.2)) ↔ _
  rw [denote_readbackFiniteExitEntry_proof, denote_readbackFiniteExitEntry_proof]
  rfl

theorem denote_readbackFiniteExitEntry_map_proof
    (g : SignatureMap P.Instr Q.Instr τ υ ε δ) [g.PreservesProducts] [g.PreservesSums]
    (K : CoherentRegionModel J Q) (c : FiniteExit P.Instr L β) :
    denoteRanked J K ((readbackFiniteExitEntry c).mapSignature g) =
      denoteRanked J K (readbackFiniteExitEntry (c.mapSignature g)) := by
  rw [denote_readbackFiniteExitEntry_proof]
  exact eq_of_heq ((denoteRanked_map g K (readbackFiniteExitEntry c)).symm.trans
    ((heq_of_eq (denote_readbackFiniteExitEntry_proof
      (K.pullbackOfWitness g (regionWitnessPullback g K)) c)).trans
      (denoteFiniteExit_pullback g K c)))

theorem sat_readbackFiniteExit_map_proof
    (g : SignatureMap P.Instr Q.Instr τ υ ε δ) [g.PreservesProducts] [g.PreservesSums]
    (K : (rankedRoom J Q).Mod) (e : FiniteExitEquation P) :
    (rankedRoom J Q).Sat K (mapRanked g (readbackFiniteExit e)) ↔
      (rankedRoom J Q).Sat K (readbackFiniteExit (mapFiniteExit g e)) := by
  change (denoteRanked J K.fromShrinkHoms.as ((readbackFiniteExitEntry e.2.1).mapSignature g) =
    denoteRanked J K.fromShrinkHoms.as ((readbackFiniteExitEntry e.2.2).mapSignature g)) ↔ _
  rw [denote_readbackFiniteExitEntry_map_proof, denote_readbackFiniteExitEntry_map_proof]
  rfl

end Silmaril.Isotope.Institution.Acyclic.Captured
