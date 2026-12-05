module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Branch.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Branch.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Branch.Example

/-! # Regression: a real RTL table with a capture-driven silent branch

`spinR`:
- runs `r := query(κ)`, a visible request whose operand is the read-only
  capture;
- then a silent row `case κ { br N2 () } { br N9 () }`. On `inl` it enters
  the two-row silent cycle `N2 ↔ N3`; on `inr` it takes the second ordered
  exit.

`retR` returns through the first exit after the same request.

**Checked on the written tables:**
- elaboration (`spinR_accepted'`, `retR_accepted'`);
- read-only capture registers (`ReadOnly`, by evaluation);
- the branch tables `spinT`, `retT`: forwarding terminators checked on
  source syntax, the typing witness computed by `Body.check?`, and the spin
  choice evaluated per valuation.

**Results:**
- `spin_ret_iff'`: the compiled RTL iff, instantiated. Validity holds iff
  the actual mutable RTL runs agree for every total choice, valuation and
  matching initial stores.
- `spin_ret_invalid'`: the pair is not valid. At `κ = inl`, after
  `query(inl ())` answered `inl ()`, `spinR` diverges silently and records
  no exit, while `retR` returns.
- `spin_ret_choiceObs_ne'`: hence some actual mutable RTL runs disagree.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.BranchExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.ForwardExample (QOp exitD)
open ObserveExample (N)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)

theorem spinR_accepted' : elaborateCaptures spinR exits ![N 7] = some spinG := spinR_accepted
theorem retR_accepted' : elaborateCaptures retR exits ![N 7] = some retG := retR_accepted
theorem spinR_readOnly' : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image ![N 7]) spinR := spinR_readOnly
theorem retR_readOnly' : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image ![N 7]) retR := retR_readOnly

theorem spin_ret_iff' (hg : LambdaSSA.Region.HasType capβ.toList spinG.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType capβ.toList retG.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QOp) capβ, ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QOp)),
        (∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store (![N 7] i)) →
        (∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store' (![N 7] i)) →
        choiceObs false ch spinR exits store PE = choiceObs false ch retR exits store' PE :=
  spin_ret_iff hg hg'

/-- **A silent spin after the request is not a return after it.** -/
theorem spin_ret_invalid' (hg : LambdaSSA.Region.HasType capβ.toList spinG.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType capβ.toList retG.erase (List.ofFn exitD)) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' :=
  spin_ret_invalid hg hg'

theorem spin_ret_choiceObs_ne' :
    ¬ ∀ ch, ChoiceTotal false ch → ∀ ρ : BoundEnv (CVal Unit QOp) capβ,
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QOp)),
        (∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store (![N 7] i)) →
        (∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store' (![N 7] i)) →
        choiceObs false ch spinR exits store PE = choiceObs false ch retR exits store' PE :=
  spin_ret_choiceObs_ne

end Silmaril.Isotope.Bridge.NamedFlat.BranchExample
