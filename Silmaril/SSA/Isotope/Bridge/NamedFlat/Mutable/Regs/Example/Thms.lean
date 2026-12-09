module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Regs.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Regs.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Regs.Example

/-! # Regression: two Boolean registers, one updated and one preserved

- `twoR_accepted'`, `staleTwoR_accepted'`: the elaborator emits exactly
  `twoG` and `staleTwoG`. The backedge of `twoG` carries the new `a` (the
  reply) and the unchanged `b`, in layout order. The backedge of `staleTwoG`
  carries the old `a` and the old `b`.
- `two_typed'`, `staleTwo_typed'`: both sources check against the declared
  layout `a, b : unit + unit`, from the sources alone.
- `two_stale_iff'`: the several-register compiled iff, instantiated.
- `choiceObs_two_ne_stale'`: from `a = inl ()`, `b = inr ()`, under every
  choice, both runs first ask `query((inl (), inr ()))`. After the reply
  `inr ()`, `twoR` asks `query((inr (), inr ()))` and `staleTwoR` asks
  `query((inl (), inr ()))`, so the typed observations differ.
- `two_stale_invalid'`: hence the two compilations are not compiled-valid.
  A stale (or reordered) packet is detected through the iff, not by
  comparing syntax.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.TwoRegExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open ObserveExample (N)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)

theorem twoR_accepted' : compile twoR exits (fun i => (regs.map Prod.fst)[i]) = some twoG := twoR_accepted
theorem staleTwoR_accepted' : compile staleTwoR exits (fun i => (regs.map Prod.fst)[i]) = some staleTwoG :=
  staleTwoR_accepted
theorem two_typed' : regsTypedD twoR exits regs exitD (fun _ => none) = true := two_typed
theorem staleTwo_typed' : regsTypedD staleTwoR exits regs exitD (fun _ => none) = true := staleTwo_typed

/-- **The compiled iff for two registers.** -/
theorem two_stale_iff'
    (hg : LambdaSSA.Region.HasType (regsβ regs).toList twoG.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ regs).toList staleTwoG.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit Q2) (regsβ regs),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit Q2)),
        (∀ i : Fin (regs.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (regs.map Prod.fst)[i]) →
        (∀ i : Fin (regs.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (regs.map Prod.fst)[i]) →
        choiceObs false ch twoR exits store PE = choiceObs false ch staleTwoR exits store' PE :=
  two_stale_iff hg hg'

/-- **Both registers are observed**: one updated, one preserved. -/
theorem choiceObs_two_ne_stale' (ch : Choice Unit Q2) :
    choiceObs (false : Bool) ch twoR exits (upd (fun _ => .inr .unit) (N 7) (.inl .unit)) PE ≠
      choiceObs (false : Bool) ch staleTwoR exits (upd (fun _ => .inr .unit) (N 7) (.inl .unit)) PE :=
  choiceObs_two_ne_stale ch

/-- **The stale packet is not compiled-valid.** -/
theorem two_stale_invalid'
    (hg : LambdaSSA.Region.HasType (regsβ regs).toList twoG.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ regs).toList staleTwoG.erase (List.ofFn exitD)) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' :=
  two_stale_invalid hg hg'

end Silmaril.Isotope.Bridge.NamedFlat.TwoRegExample
