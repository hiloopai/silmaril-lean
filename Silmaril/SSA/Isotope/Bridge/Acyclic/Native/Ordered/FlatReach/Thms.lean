module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Exit.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FixedJ.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExit.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FlatReach

/-! # Ordered validity of reachable-ranked flat tables at their original exits

Typed flat tables `g : FiniteCFG Σ' blocks exits n` over `TSig`, checked by the
**reachable-only** rank check `FlatLetCase.entryCheck`. Rows not reachable
from the entry are not inspected, may be cyclic, and carry no further
condition. Rows may use `let₂`. The exits are `List.ofFn D` (payload types
may repeat).

- **`FlatLetCase.compileReachable_unpack`**: the original native CFG `g.erase`
  is natively equal (`PureReplayEqv`) to the existing compiled code decoded at
  the original exits, `unpackLink (List.ofFn D) ((compileReachable w r).guardedSSA
  0)`. The chain is:
  - the native replay to the structured expansion (`exitReachable_replay`,
    which discards dead rows without assuming them acyclic);
  - the native pack/unpack round trip of #8569;
  - the written-code round trips (`Code.roundTrip_in`) of the expansion's
    encoding and of `compileReachable`, which emit the same LetCase term
    (`exitReachable_term`);
- **`FlatLetCase.exitLe_iff_valid`**: native ordered replay `ExitLe` between
  two original flat regions is exactly their native ordered validity, at the
  original exits;
- `FlatLetCase.exitLe_iff_refine`: exactly compiled refinement of the terms
  emitted by `compileReachable` (translated derivability, not a native flat
  rewrite; the native statement is `ExitLe`);
- `FlatLetCase.exitLe_iff_traceValid`: exactly validity at the one fixed
  `JT`, `MT`, `traceHomPreorder` (#8603).

Every native step is a closure rule of `PureReplayEqv` (once-bound CFG η,
local branch β, outward CFG elimination, pack/unpack, return fusion). No
erased-tree agreement is used. Not covered: tables whose reachable rows are
cyclic.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open Region (packedExitType)
open LetIter.Semantics.Categorical (ofTypeModel)
open LetIter.Semantics.Categorical.Ordered.TraceModel (traceHomPreorder)
open LetCase.LocallyNameless (Refinement)
open LetCase.Structural.Reply (Γ₀)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)
open FlatLetCase (Witness entryCheck compileReachable)

variable {α : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]
  {n : Nat} {β : BoundCtx (Ty α) n} {blocks blocks' exits : Nat} {Rr : Fin blocks → Ty α}
  {Rr' : Fin blocks' → Ty α} {D : Fin exits → Ty α}
  {g : FiniteCFG (TSig G gsrc gtrg K P src trg a₀) blocks exits n}
  {g' : FiniteCFG (TSig G gsrc gtrg K P src trg a₀) blocks' exits n}

local notation "Q" => LetCase.Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))
local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

omit [∀ k, Preorder (P k)] in
/-- **The original flat CFG is natively the decoded compiled code** at the
original exits. -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.compileReachable_unpack
    (w : Witness g β Rr D) (ranked : entryCheck g = true) :
    PureReplayEqv TEff.pure β.toList g.erase
      (unpackLink (List.ofFn D) ((compileReachable w ranked).guardedSSA 0)) (List.ofFn D) :=
  compileReachable_unpack_proof w ranked

/-- **Completeness at the original flat interface.** -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.exitLe_iff_valid
    (w : Witness g β Rr D) (r : entryCheck g = true)
    (w' : Witness g' β Rr' D) (r' : entryCheck g' = true) :
    ExitLe β (List.ofFn D) g.erase g'.erase ↔
      Morphism.SSAIter.OrderedRegionValidity TEff.pure R w.flatTyped.erase w'.flatTyped.erase :=
  flat_exitLe_iff_valid_proof w r w' r'

/-- `ExitLe` between flat tables is compiled refinement of their emitted terms. -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.exitLe_iff_refine
    (w : Witness g β Rr D) (r : entryCheck g = true)
    (w' : Witness g' β Rr' D) (r' : entryCheck g' = true) :
    ExitLe β (List.ofFn D) g.erase g'.erase ↔
      Refinement TEff.pure Γ₀ Q β (compileReachable w r).toLetCase.1 (compileReachable w' r').toLetCase.1
        (packedExitType (List.ofFn D)) :=
  flat_exitLe_iff_refine_proof w r w' r'

/-- `ExitLe` between flat tables is validity at the fixed `JT`, `MT`,
`traceHomPreorder`. -/
theorem _root_.Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.exitLe_iff_traceValid
    (w : Witness g β Rr D) (r : entryCheck g = true)
    (w' : Witness g' β Rr' D) (r' : entryCheck g' = true) :
    ExitLe β (List.ofFn D) g.erase g'.erase ↔
      FixedInterpretationValidity TEff.pure R
        (CategoryTheory.Kleisli.Adjunction.toKleisli
          (CategoryTheory.ofTypeMonad (CObs α (TSig G gsrc gtrg K P src trg a₀))))
        (ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg a₀))) (fun X Y => traceHomPreorder X Y)
        w.flatTyped.erase w'.flatTyped.erase :=
  flat_exitLe_iff_traceValid_proof w r w' r'

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
