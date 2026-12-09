module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FixedJ.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExitExample.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.InstitutionExample.Defs

/-! # Regression: fixed-functor reflection at two equal-payload exits

At the written two-exit code of `MultiExitExample` (signature of
`PreTestKTreeReqExample`, exits `[(), ()]`):

- **`swap_collapse`**: swapping the two equal-payload exits is valid at the
  collapsed functor `JCollapse`, but it is not native ordered replay;
- `key_collapse`: the strict request key `twoExit hi ⊑ twoExit lo` is also
  valid at `JCollapse`, but it is not native ordered replay;
- **`collapse_incomplete`**: so completeness at an arbitrary fixed functor
  fails, and `collapse_not_testReflecting`: `JCollapse` is not
  test-reflecting;
- **`swap_trace_not`**, `key_trace`: at the one fixed `JT`, `MT`,
  `traceHomPreorder` both are refuted, and the live key `lo ⊑ hi` holds;
- `swap_reflected_collapse` / `swap_reflected_trace_not`: in reflected-model
  form, every admissible model over `JCollapse` satisfies the packed swapped
  sentence, but not every admissible model over `JT` does.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.FixedJExample

open CategoryTheory
open LetIter.Semantics.Categorical (ofTypeModel)
open LetIter.Semantics.Categorical.Ordered.TraceModel (traceHomPreorder)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs)
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa rtrg)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig)
open MultiExitExample (exits twoExit swapExit twoExit_swap_not twoExit_strict)
open Institution.Acyclic.Native.Ordered (OrderedRegionModel Admissible packedPair)
open Institution.Acyclic.Native.Ordered.Example (sig swapSentence)

local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := Unit)
  (gsrc := fun _ => N) (gtrg := fun _ => LetCase.Structural.Finite.Stop.PureAtom.PreProd.PTy.atom ())
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ()))
local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs Unit Sig))
local notation "MT" => ofTypeModel (CVal Unit Sig)
local notation "TraceValid" =>
  FixedInterpretationValidity TEff.pure R JT MT (fun X Y => traceHomPreorder X Y)

/-- **Two equal-payload exits swapped**: valid at the collapsed functor, not
native ordered replay. -/
theorem swap_collapse (l l' : Lv) :
    FixedRegionValidity TEff.pure R JCollapse (twoExit l).toSSA_hasType (swapExit l').toSSA_hasType ∧
      ¬ ExitLe Δa exits (twoExit l).toSSA (swapExit l').toSSA :=
  ⟨fixedRegionValidity_collapse _ _ _ _, twoExit_swap_not l l'⟩

/-- **A strict request key**: valid at the collapsed functor, not native
ordered replay. -/
theorem key_collapse :
    FixedRegionValidity TEff.pure R JCollapse (twoExit .hi).toSSA_hasType (twoExit .lo).toSSA_hasType ∧
      ¬ ExitLe Δa exits (twoExit .hi).toSSA (twoExit .lo).toSSA :=
  ⟨fixedRegionValidity_collapse _ _ _ _, twoExit_strict.1.2⟩

/-- **Completeness at an arbitrary fixed functor fails.** -/
theorem collapse_incomplete :
    ¬ ∀ p q : FiniteExit Sig exits Δa,
      FixedRegionValidity TEff.pure R JCollapse p.toSSA_hasType q.toSSA_hasType →
        ExitLe Δa exits p.toSSA q.toSSA :=
  fun h => twoExit_swap_not .lo .lo (h _ _ (fixedRegionValidity_collapse _ _ _ _))

theorem collapse_not_testReflecting :
    ¬ TestReflecting Unit (fun _ => N) (fun _ => .atom ()) Bool (fun _ => Lv) (fun _ => N) rtrg () JCollapse :=
  not_testReflecting_collapse (twoExit_swap_not .lo .lo)

/-- **The one fixed `JT` separates the swapped exits.** -/
theorem swap_trace_not (l l' : Lv) :
    ¬ TraceValid (twoExit l).toSSA_hasType (swapExit l').toSSA_hasType :=
  fun h => twoExit_swap_not l l' (((twoExit l).exitLe_iff_traceValid (swapExit l')).mpr h)

theorem key_trace :
    TraceValid (twoExit .lo).toSSA_hasType (twoExit .hi).toSSA_hasType ∧
      ¬ TraceValid (twoExit .hi).toSSA_hasType (twoExit .lo).toSSA_hasType :=
  ⟨((twoExit .lo).exitLe_iff_traceValid _).mp twoExit_strict.1.1,
    fun h => twoExit_strict.1.2 (((twoExit .hi).exitLe_iff_traceValid _).mpr h)⟩

/-- In reflected-model form, every admissible model over `JCollapse`
satisfies the packed swapped sentence. -/
theorem swap_reflected_collapse (l l' : Lv) (K : OrderedRegionModel JCollapse sig) (hK : Admissible K) :
    Institution.Refinement.Pair.Holds K.reflectedAlgebra (packedPair (swapSentence l l')) :=
  Institution.Acyclic.Native.Ordered.reflected_holds_collapse _ K hK

theorem swap_reflected_trace_not (l l' : Lv) :
    ¬ ∀ K : OrderedRegionModel JT sig, Admissible K →
      Institution.Refinement.Pair.Holds K.reflectedAlgebra (packedPair (swapSentence l l')) :=
  fun h => twoExit_swap_not l l' ((Institution.Acyclic.Native.Ordered.exitLe_iff_reflected_trace (swapSentence l l')).mpr h)

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.FixedJExample
