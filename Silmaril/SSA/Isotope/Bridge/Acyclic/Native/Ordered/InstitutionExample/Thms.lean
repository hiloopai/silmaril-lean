module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.InstitutionExample.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Institution.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExitExample.Thms

/-! # Regression: two equal-payload exits and a label reindexing, institutionally

- `raise_twoExit` / `raise_swapExit`: relabelling along `raise` sends the
  written code with label `l` to the code with label `hi`, as native regions;
- **`raise_sat`**: the satisfaction condition of the written finite-exit
  institution along `raise`, at the actual sentence, in every ordered model:
  the relabelled sentence holds exactly when the original holds in the reduct;
- **`live_pack`**: the packed sentence holds exactly when the two-exit
  sentence does, in every ordered model (`packLe_iff`);
- **`live_entails`** / **`swap_not_entails`**: native ordered replay of the
  live-exit refinement `lo ⊑ hi` is entailment of its packed LetCase sentence
  in the LetCase refinement institution; the swap of the two exits of equal
  payload type is not entailed, for any labels;
- **`raise_live`**: `exitLe_relabel` carries the derivation along `raise`;
  `raise_swap_not`: the relabelled swap is still rejected.
-/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered.Example

open CategoryTheory CategoryTheory.Limits
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa)
open LambdaSSA.Acyclic.Native (ExitLe)
open LambdaSSA.Acyclic.Native.MultiExitExample (exits twoExit swapExit twoExit_native twoExit_swap_not)

set_option backward.isDefEq.respectTransparency false

theorem raise_twoExit (l : Lv) : (relabelExit raise (twoExit l)).toSSA = (twoExit .hi).toSSA := rfl

theorem raise_swapExit (l : Lv) : (relabelExit raise (swapExit l)).toSSA = (swapExit .hi).toSSA := rfl

/-- **The live-exit refinement is entailed** in the LetCase refinement
institution, as its packed LetCase sentence: its native derivation
(`twoExit_native`) through `exitLe_iff_entails`. -/
theorem live_entails : packedEntails (twoExit .lo).encode.toLetCase (twoExit .hi).encode.toLetCase :=
  (exitLe_iff_entails (liveSentence .lo .hi)).mp (twoExit_native rfl)

/-- **Swapping two exits of the same payload type is not entailed**, for any
labels. -/
theorem swap_not_entails (l l' : Lv) : ¬ packedEntails (twoExit l).encode.toLetCase (swapExit l').encode.toLetCase :=
  fun h => twoExit_swap_not l l' ((exitLe_iff_entails (swapSentence l l')).mpr h)

/-- **The derivation is carried along the order-preserving reindexing `raise`.** -/
theorem raise_live :
    ExitLe Δa exits (relabelExit raise (twoExit .lo)).toSSA (relabelExit raise (twoExit .hi)).toSSA :=
  exitLe_relabel (fun _ _ => Lv.hi) (fun _ _ _ _ => le_rfl) (twoExit_native rfl)

/-- The relabelled swap is still rejected. -/
theorem raise_swap_not (l l' : Lv) :
    ¬ ExitLe Δa exits (relabelExit raise (twoExit l)).toSSA (relabelExit raise (swapExit l')).toSSA := by
  rw [raise_twoExit, raise_swapExit]
  exact twoExit_swap_not .hi .hi

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]

/-- **The satisfaction condition along `raise`, at the actual sentence**, in
every ordered model: the relabelled sentence holds exactly when the original
holds in the reduct. -/
theorem raise_sat (K : (orderedExitRoom J sig).Mod) (l l' : Lv) :
    (orderedExitRoom J sig).Sat K (mapExit raise (liveSentence l l')) ↔
      (orderedExitRoom J sig).Sat ((exitCorridor raise).mod.obj K) (liveSentence l l') :=
  (exitCorridor raise).sat K (liveSentence l l')

variable [FreydCategory.CentralUnit J]

/-- **Packing the two-exit sentence is exact in every ordered model.** -/
theorem live_pack (K : OrderedRegionModel J sig) (l l' : Lv) :
    RegionLe J K (packedSentence (liveSentence l l')) ↔ RegionLe J K (nativeSentence (liveSentence l l')) :=
  packLe_iff K (liveSentence l l')

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered.Example
