module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Example

/-! # Regression: two blocks with different argument types

- `argR_accepted'`, `staleArgR_accepted'`: the elaborator emits exactly
  `argG` and `staleArgG`. Row `A` (`p : unit`) passes the reply as `B`'s
  argument and the written register in the packet. Row `B`
  (`p : unit + unit`) loops with `(z, (a, ()))` in `argG` and with
  `(p, (a, ()))` in `staleArgG`.
- `arg_typed'`, `staleArg_typed'`: both sources check against the label
  types `A : unit`, `B : unit + unit` and the register `a : unit + unit`,
  from the sources alone. `unitArg_rejected'`: with `B : unit`, the jump
  `br B y` with a Boolean `y` is rejected.
- `arg_stale_iff'`: the compiled iff with per-label argument types,
  instantiated.
- `choiceObs_arg_ne_stale'`: from `a = inl ()`, under every choice, both
  runs ask `qa(inl ())`, then `qb((inr (), inl ()))` after the reply
  `inr ()`. After the reply `inl ()`, `argR` asks `qb((inl (), inl ()))` and
  `staleArgR` asks `qb((inr (), inl ()))`. The argument changed while the
  register was preserved, and the request observes both.
- `arg_stale_invalid'`: hence the two compilations are not compiled-valid.
  A stale argument is detected through the iff, not by comparing syntax.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.ArgExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open ObserveExample (N)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)

theorem argR_accepted' : compile argR exits (fun i => (regs.map Prod.fst)[i]) = some argG := argR_accepted
theorem staleArgR_accepted' : compile staleArgR exits (fun i => (regs.map Prod.fst)[i]) = some staleArgG :=
  staleArgR_accepted
theorem arg_typed' : argsTypedD argR exits regs ptys exitD (fun _ => none) = true := arg_typed
theorem staleArg_typed' : argsTypedD staleArgR exits regs ptys exitD (fun _ => none) = true := staleArg_typed
theorem unitArg_rejected' : argsTypedD argR exits regs (fun _ => .unit) exitD (fun _ => none) = false :=
  unitArg_rejected

/-- **The compiled iff for the two-block table.** -/
theorem arg_stale_iff'
    (hg : LambdaSSA.Region.HasType (regsβ regs).toList argG.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ regs).toList staleArgG.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QA) (regsβ regs),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QA)),
        (∀ i : Fin (regs.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (regs.map Prod.fst)[i]) →
        (∀ i : Fin (regs.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (regs.map Prod.fst)[i]) →
        choiceObs false ch argR exits store PE = choiceObs false ch staleArgR exits store' PE :=
  arg_stale_iff hg hg'

/-- **The argument and the register are both observed.** -/
theorem choiceObs_arg_ne_stale' (ch : Choice Unit QA) :
    choiceObs (false : Bool) ch argR exits (fun _ => .inl .unit) PE ≠
      choiceObs (false : Bool) ch staleArgR exits (fun _ => .inl .unit) PE :=
  choiceObs_arg_ne_stale ch

/-- **The stale argument is not compiled-valid.** -/
theorem arg_stale_invalid'
    (hg : LambdaSSA.Region.HasType (regsβ regs).toList argG.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ regs).toList staleArgG.erase (List.ofFn exitD)) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' :=
  arg_stale_invalid hg hg'

end Silmaril.Isotope.Bridge.NamedFlat.ArgExample
