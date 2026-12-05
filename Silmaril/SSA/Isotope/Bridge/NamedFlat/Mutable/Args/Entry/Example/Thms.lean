module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Entry.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Entry.Example

/-! # Regression: a Boolean entry argument

- `entryR_accepted'`, `resetR_accepted'`: the elaborator emits exactly
  `entryG` and `resetG`. Both entries jump to `A` with `(bv 0, (bv 1, ()))`:
  the entry argument `p` and the initial register `a`, two separate inputs.
  `entryG`'s row `A` forwards `(p, (a, ()))` to `B`, and `resetG`'s forwards
  `(inl (), (a, ()))`.
- `entry_typed'`, `reset_typed'`: both sources check with `p : unit + unit`
  at every label and `a : unit + unit`. `reset_needs_annotation'`: the reset
  write `p := inl ()` is rejected without a declared type.
- `entry_reset_iff'`: the compiled iff with an external entry argument,
  instantiated. It ranges over every entry value and initial register value.
- `choiceObs_entry_ne_reset'`: from `p = inr ()` and `a = inl ()`, under every
  choice, both runs ask `qa(inl ())`, reading only the independently
  initialized register. After the reply `inr ()`, `entryR` asks
  `qb((inr (), inl ()))` and `resetR` asks `qb((inl (), inl ()))`.
- `entry_reset_invalid'`: hence resetting the entry argument is not
  compiled-valid. It is detected through the iff, not by comparing syntax.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.EntryExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open ObserveExample (N)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)

theorem entryR_accepted' : compile entryR exits (fun i => (ins.map Prod.fst)[i]) = some entryG := entryR_accepted
theorem resetR_accepted' : compile resetR exits (fun i => (ins.map Prod.fst)[i]) = some resetG := resetR_accepted
theorem entry_typed' : argsTypedD entryR exits regs ptys exitD (fun _ => none) = true := entry_typed
theorem reset_typed' : argsTypedD resetR exits regs ptys exitD resetAnn = true := reset_typed
theorem reset_needs_annotation' : argsTypedD resetR exits regs ptys exitD (fun _ => none) = false :=
  reset_needs_annotation

/-- **The compiled iff with a Boolean entry argument.** -/
theorem entry_reset_iff'
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList entryG.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList resetG.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QE) (regsβ ins),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QE)),
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (ins.map Prod.fst)[i]) →
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (ins.map Prod.fst)[i]) →
        choiceObs false ch entryR exits store PE = choiceObs false ch resetR exits store' PE :=
  entry_reset_iff hg hg'

/-- **Resetting the entry argument is observable.** -/
theorem choiceObs_entry_ne_reset' (ch : Choice Unit QE) :
    choiceObs (false : Bool) ch entryR exits (upd (fun _ => .inl .unit) (N 10) (.inr .unit)) PE ≠
      choiceObs (false : Bool) ch resetR exits (upd (fun _ => .inl .unit) (N 10) (.inr .unit)) PE :=
  choiceObs_entry_ne_reset ch

/-- **The reset is not compiled-valid.** -/
theorem entry_reset_invalid'
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList entryG.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList resetG.erase (List.ofFn exitD)) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' :=
  entry_reset_invalid hg hg'

end Silmaril.Isotope.Bridge.NamedFlat.EntryExample
