module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Rows.Cert.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Rows.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Rows.Cert.Example

/-! # Regression: a two-request RTL block reading a capture

Every hypothesis of `compiledRegionValidity_iff_choiceObs_certified` is
checked on two written RTL tables:
- both are accepted by the capture-exposing elaborator, with known graphs
  (`twoReqR_elaborateCaptures'`, `splitR_elaborateCaptures'`);
- the capture register is read-only in both: nothing writes it and no block
  parameter is it (`ReadOnly`, by evaluation);
- the single capture is trivially distinct, and enumeration-typed;
- `poll` is visible;
- the elaborations carry open certificates (`twoReqC`, `splitC`) on the very
  same graphs, with enumeration row, phase and capture types.

`twoReqR` is genuinely multi-request: its block `0` is not one-request
(`twoReqR_not_oneRequest'`). In its elaboration, the later request's
continuation reads the capture as `bv 5` and returns the first result as
`bv 2` (`twoReqG_row0'`).

**Proved without assuming validity.**
1. At every valuation, the specialized certificate's progress step is
   exactly the specialized elaboration of `splitR`.
2. So the compiled regions are repaired-valid (`twoReq_split_valid'`),
   through #7965's valuation lemma.
3. Hence, by the iff, for every total choice, every valuation of `x`, and
   any stores holding it, the actual mutable RTL runs of the two tables have
   equal typed weak observations (`twoReq_split_choiceObs`).

The capture is read-only throughout every run; writable registers are not
claimed.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.CertExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.RunExample (PollOp)
open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)
open ObserveExample (N)

local notation "PE" => packedExitType (List.ofFn exitD)

/-- `poll` is a visible request. -/
theorem poll_visible : ∀ f : PollOp, ¬ IsPure (false : Bool) f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

theorem twoReqR_elaborateCaptures' : elaborateCaptures twoReqR [N 9] ![N 7] = some twoReqG :=
  twoReqR_elaborateCaptures
theorem splitR_elaborateCaptures' : elaborateCaptures splitR [N 9] ![N 7] = some splitG :=
  splitR_elaborateCaptures
theorem twoReqR_readOnly' : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image ![N 7]) twoReqR := twoReqR_readOnly
theorem splitR_readOnly' : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image ![N 7]) splitR := splitR_readOnly
theorem twoReqR_not_oneRequest' : twoReqR.oneRequestBlocks = false := twoReqR_not_oneRequest

theorem twoReqG_row0' : twoReqG.block 0 =
    .let₁ (.op .poll .unit) (.let₁ (.bv 0) (.let₁ (.op .poll .unit) (.case (.bv 0)
      (.case (.bv 5) (.br 1 .unit) (.br 0 .unit)) (.br 2 (.bv 2))))) := twoReqG_row0

theorem twoReqC_pending : twoReqC.pending = 1 := rfl
theorem splitC_pending : splitC.pending = 0 := rfl

/-- **The certified RTL iff, instantiated.** -/
theorem twoReq_split_iff :
    RepairedRegionValidity (false : Bool) (LambdaSSA.FiniteCFG.HasType.erase twoReqW.typed)
        (LambdaSSA.FiniteCFG.HasType.erase splitW.typed) ↔
      ∀ ch, ChoiceTotal false ch → ∀ ρ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) capCtx,
        ∀ store store' : ULift.{1} Nat → Value (ULift.{1} (RAtom Unit PollOp)),
          (∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store (![N 7] i)) →
          (∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store' (![N 7] i)) →
          choiceObs false ch twoReqR [N 9] store PE = choiceObs false ch splitR [N 9] store' PE :=
  compiledRegionValidity_iff_choiceObs_certified poll_visible twoReqR splitR [N 9] ![N 7]
    (fun a b _ => Subsingleton.elim a b) twoReqR_elaborateCaptures splitR_elaborateCaptures twoReqR_readOnly
    splitR_readOnly capCtx_enum twoReqC splitC rfl rfl _ _

/-- **The compiled regions are valid**, by derivation at every valuation. -/
theorem twoReq_split_valid' :
    RepairedRegionValidity (false : Bool) (LambdaSSA.FiniteCFG.HasType.erase twoReqW.typed)
      (LambdaSSA.FiniteCFG.HasType.erase splitW.typed) :=
  twoReq_split_valid

/-- **The actual mutable RTL runs agree** at every choice, valuation and matching stores. -/
theorem twoReq_split_choiceObs (ch : Choice Unit PollOp) (htot : ChoiceTotal false ch)
    (ρ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) capCtx)
    (store store' : ULift.{1} Nat → Value (ULift.{1} (RAtom Unit PollOp)))
    (hs : ∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store (![N 7] i))
    (hs' : ∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store' (![N 7] i)) :
    choiceObs false ch twoReqR [N 9] store PE = choiceObs false ch splitR [N 9] store' PE :=
  twoReq_split_iff.mp twoReq_split_valid ch htot ρ store store' hs hs'

end Silmaril.Isotope.Bridge.NamedFlat.CertExample
