module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentExit.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentExit.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentExit.Example

/-! # Regression: a silent entry that may exit immediately

- `exitS'`, `labelS'`, `payloadS'`: all three tables meet the fragment, from
  the sources. The entry row `S0` is call-free and jumps to the visible `A`
  or to an ordered exit.
- `exit_typed'`, `label_typed'`, `payload_typed'` and the `_accepted'`
  theorems: typed and accepted. The payload variant annotates its constant.
- `choiceObs_visible'`: on `p = inl ()`, the Boolean picks the visible `A`.
  The run can stop pending on `q((inl (), inl ()))`.
- `choiceObs_immediate'`: on `p = inr ()`, the run exits at once through `X`
  with the original payload `inr ()`. It makes no request.
- `exit_label_iff'`, `exit_payload_iff'`: the compiled iff with immediate
  exits, instantiated.
- `choiceObs_exit_ne_label'`, `choiceObs_exit_ne_payload'`: changing the
  exit's label (`X` → `Y`) or its payload (`w` → `inl ()`) changes the
  observation on `p = inr ()`.
- `exit_label_invalid'`, `exit_payload_invalid'`: neither change is
  compiled-valid.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.SilentExitExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open ObserveExample (N)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LambdaSSA.Semantics.Interaction (Event)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CCall CEvent Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)
local notation "PE" => packedExitType (List.ofFn exitD)

def exitS' : SilentExitSource Reg Reg QX exitR regs (N 10) rank entryRows := exitS
def labelS' : SilentExitSource Reg Reg QX labelR regs (N 10) rank entryRows := labelS
def payloadS' : SilentExitSource Reg Reg QX payloadR regs (N 10) rank entryRows := payloadS

theorem exit_typed' : argsTypedD exitR exits regs ptys exitD (fun _ => none) = true := exit_typed
theorem label_typed' : argsTypedD labelR exits regs ptys exitD (fun _ => none) = true := label_typed
theorem payload_typed' : argsTypedD payloadR exits regs ptys exitD annC = true := payload_typed
theorem exitR_accepted' :
    (compile exitR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true :=
  exitR_accepted
theorem labelR_accepted' :
    (compile labelR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true :=
  labelR_accepted
theorem payloadR_accepted' :
    (compile payloadR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true :=
  payloadR_accepted

/-- **`p = inl ()` reaches the visible block.** -/
theorem choiceObs_visible' (ch : Choice Unit QX) :
    ((.error ⟨QX.q, ((Sum.inl PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QX (.product UU UU))⟩, 1) :
      Except (CCall Unit QX) (CVal Unit QX PE) × FreeMonoid (CEvent Unit QX)) ∈
      choiceObs (false : Bool) ch exitR exits (fun _ => .inl .unit) PE :=
  choiceObs_visible ch

/-- **`p = inr ()` exits immediately**, through `X` with `inr ()`. -/
theorem choiceObs_immediate' (ch : Choice Unit QX) :
    choiceObs (false : Bool) ch exitR exits (upd (fun _ => .inl .unit) (N 10) (.inr .unit)) PE =
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs PE
        (pure (packedExitValue 0 (.inr .unit)) : Tree (Event QX (RAtom Unit QX)) (Value (RAtom Unit QX))) :=
  choiceObs_immediate_eq ch

/-- **The compiled iff, changing the exit label.** -/
theorem exit_label_iff'
    {g : LambdaSSA.FiniteCFG QX (CFG.Cyclic.Versioning.compile exitR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QX (CFG.Cyclic.Versioning.compile labelR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile exitR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile labelR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QX) (regsβ ins),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QX)),
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (ins.map Prod.fst)[i]) →
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (ins.map Prod.fst)[i]) →
        choiceObs false ch exitR exits store PE = choiceObs false ch labelR exits store' PE :=
  exit_label_iff accepted accepted' hg hg'

/-- **The compiled iff, changing the exit payload.** -/
theorem exit_payload_iff'
    {g : LambdaSSA.FiniteCFG QX (CFG.Cyclic.Versioning.compile exitR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QX (CFG.Cyclic.Versioning.compile payloadR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile exitR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile payloadR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QX) (regsβ ins),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QX)),
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (ins.map Prod.fst)[i]) →
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (ins.map Prod.fst)[i]) →
        choiceObs false ch exitR exits store PE = choiceObs false ch payloadR exits store' PE :=
  exit_payload_iff accepted accepted' hg hg'

/-- **The exit label is observable.** -/
theorem choiceObs_exit_ne_label' (ch : Choice Unit QX) :
    choiceObs (false : Bool) ch exitR exits (upd (fun _ => .inl .unit) (N 10) (.inr .unit)) PE ≠
      choiceObs (false : Bool) ch labelR exits (upd (fun _ => .inl .unit) (N 10) (.inr .unit)) PE :=
  choiceObs_exit_ne_label ch

/-- **The exit payload is observable.** -/
theorem choiceObs_exit_ne_payload' (ch : Choice Unit QX) :
    choiceObs (false : Bool) ch exitR exits (upd (fun _ => .inl .unit) (N 10) (.inr .unit)) PE ≠
      choiceObs (false : Bool) ch payloadR exits (upd (fun _ => .inl .unit) (N 10) (.inr .unit)) PE :=
  choiceObs_exit_ne_payload ch

/-- **Changing the immediate exit's label is not compiled-valid.** -/
theorem exit_label_invalid'
    {g : LambdaSSA.FiniteCFG QX (CFG.Cyclic.Versioning.compile exitR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QX (CFG.Cyclic.Versioning.compile labelR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile exitR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile labelR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' :=
  exit_label_invalid accepted accepted' hg hg'

/-- **Changing the immediate exit's payload is not compiled-valid.** -/
theorem exit_payload_invalid'
    {g : LambdaSSA.FiniteCFG QX (CFG.Cyclic.Versioning.compile exitR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QX (CFG.Cyclic.Versioning.compile payloadR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile exitR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile payloadR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' :=
  exit_payload_invalid accepted accepted' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat.SilentExitExample
