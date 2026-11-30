module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Institution.Readback.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Institution.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Institution.Readback.Equations

/-! # The exact image and a total denotational readback -/

@[expose] public section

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

@[simp] theorem RankedEntry.toFiniteExit_ofProgram (p : Program P.Instr β L) :
    (RankedEntry.ofProgram p).toFiniteExit = p.toFiniteExit :=
  p.toTable_render

/-- An exact equation has a ranked preimage precisely when both sides have
literal packet-grammar renderings at their common interface. -/
theorem exists_rankedFiniteExit_iff (e : FiniteExitEquation P) :
    (∃ p : RankedEquation P, rankedFiniteExit p = e) ↔ FiniteExitRenderable e :=
  exists_rankedFiniteExit_iff_proof e

/-- The exact image is closed under type-former-preserving signature maps. -/
theorem FiniteExitRenderable.mapSignature
    (g : SignatureMap P.Instr Q.Instr τ υ ε δ) [g.PreservesProducts] [g.PreservesSums]
    {e : FiniteExitEquation P} (he : FiniteExitRenderable e) :
    FiniteExitRenderable (mapFiniteExit g e) :=
  finiteExitRenderable_mapSignature_proof g he

/-- A direct branch has no exact preimage because every lowered entry is a join. -/
theorem branchEquation_not_renderable (A : τ) :
    ¬ FiniteExitRenderable (branchEquation (P := P) A) :=
  branchEquation_not_renderable_proof A

/-- In particular the exact sentence map has no section, natural or otherwise. -/
theorem rankedFiniteExit_no_section (A : τ) :
    ¬ ∃ f : FiniteExitEquation P → RankedEquation P, Function.RightInverse f rankedFiniteExit :=
  fun ⟨_f, hf⟩ => branchEquation_not_renderable A
    ((exists_rankedFiniteExit_iff (branchEquation A)).mp ⟨_, hf (branchEquation (P := P) A)⟩)

variable {V : Type x} {C : Type y} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J]

/-- Readback preserves each existing native arrow, with the original ordered exits. -/
theorem denote_readbackFiniteExitEntry (K : CoherentRegionModel J P)
    (c : FiniteExit P.Instr L β) :
    denoteRanked J K (readbackFiniteExitEntry c) = K.denoteFiniteExit J c :=
  denote_readbackFiniteExitEntry_proof K c

/-- The reverse sentence translation preserves and reflects native satisfaction
in the same coherent model. -/
theorem sat_readbackFiniteExit (K : (finiteExitRoom J P).Mod) (e : FiniteExitEquation P) :
    (rankedRoom J P).Sat K (readbackFiniteExit e) ↔ (finiteExitRoom J P).Sat K e :=
  sat_readbackFiniteExit_proof K e

/-- The reverse comparison in a fixed signature uses the same model functor. -/
noncomputable def finiteExitRankedCorridor (J : V ⥤ C) [StrongElgotFreydCategory J]
    [FreydCategory.CentralUnit J] (P : InstrSig.WithUniverses.{u, v, w} τ ε) :
    finiteExitRoom J P ⟶ rankedRoom J P :=
  ⟨readbackFiniteExit, 𝟭 _, sat_readbackFiniteExit⟩

/-- Readback commutes with signature change at the native arrows in every
target coherent model. The reduct supplies the same source interpretation
for both paths. -/
theorem denote_readbackFiniteExitEntry_map
    (g : SignatureMap P.Instr Q.Instr τ υ ε δ) [g.PreservesProducts] [g.PreservesSums]
    (K : CoherentRegionModel J Q) (c : FiniteExit P.Instr L β) :
    denoteRanked J K ((readbackFiniteExitEntry c).mapSignature g) =
      denoteRanked J K (readbackFiniteExitEntry (c.mapSignature g)) :=
  denote_readbackFiniteExitEntry_map_proof g K c

/-- Both paths around the reverse signature square have the same satisfaction
predicate, by equality of the individual arrows. -/
theorem sat_readbackFiniteExit_map
    (g : SignatureMap P.Instr Q.Instr τ υ ε δ) [g.PreservesProducts] [g.PreservesSums]
    (K : (rankedRoom J Q).Mod) (e : FiniteExitEquation P) :
    (rankedRoom J Q).Sat K (mapRanked g (readbackFiniteExit e)) ↔
      (rankedRoom J Q).Sat K (readbackFiniteExit (mapFiniteExit g e)) :=
  sat_readbackFiniteExit_map_proof g K e

end Silmaril.Isotope.Institution.Acyclic.Captured
