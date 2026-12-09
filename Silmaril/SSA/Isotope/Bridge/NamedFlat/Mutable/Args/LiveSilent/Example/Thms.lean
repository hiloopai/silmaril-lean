module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveSilent.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveSilent.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveSilent.Example

/-! # Regression: a silent write before an immediate exit

**The sources.**
- `writeL'`, `staleL'`: both tables are `LiveSilentSource`s for the selection
  `fields`. The entry row `S0` branches to the visible `A` or to the silent
  `S1`, which exits immediately.
- `writeS'`, `staleS'`: the same tables are #8357 `SilentExitSource`s with
  no live-outs.
- `write_supp'`, `stale_supp'`: the same-layout premise holds. The sources'
  own support is `a`, as is the live-out tables' support.
- `write_typed'`, `write_inv'` (and the stale versions): the sources are
  typed at the original signature and meet the exit invariant. The
  live-out tables are never rechecked.
- The `_accepted'` theorems: both sources and both live-out tables are
  accepted.

**With live-outs** (`X` selects `a`).
- `write_stale_live_iff'`: the composed iff, instantiated.
- `choiceObsLive_write_ne_stale'`: from `p = inr ()` and `a = inl ()`, both
  runs leave through `X` with payload `inr ()` and no request. `writeR`
  exposes the silently written `a = inr ()`, and `staleR` exposes the initial
  `a = inl ()`.
- `write_stale_live_invalid'`: so dropping the silent write is not
  compiled-valid. The typings exist (`write_stale_live_typed'`).

**With the store dropped** (no live-outs).
- `choiceObs_write_stale'`: for every total choice and all stores agreeing
  on `p` and `a`, the observations are equal, on both branches of `S0`.
- `write_stale_valid'`: the same two programs are compiled-valid, globally:
  for every compiled graph and typing. The typings exist
  (`write_stale_typed'`).
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.LiveSilentExample

open Silmaril.SSA.LambdaRTL
open CFG.Cyclic.LiveOut (attach)
open LambdaSSA.Acyclic.FlatLetCase
open ObserveExample (N)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)
local notation "PL" => packedExitType (List.ofFn (liveD exits exitD fields))

def writeL' : LiveSilentSource Reg Reg QL writeR regs (N 10) rank entryRows (liveNames fields) := writeL
def staleL' : LiveSilentSource Reg Reg QL staleR regs (N 10) rank entryRows (liveNames fields) := staleL
def writeS' : SilentExitSource Reg Reg QL writeR regs (N 10) rank entryRows := writeS
def staleS' : SilentExitSource Reg Reg QL staleR regs (N 10) rank entryRows := staleS

theorem write_supp' : (CFG.Cyclic.Versioning.registers writeR).filter (fun reg => decide (reg ≠ N 10)) =
    regs.map Prod.fst := write_supp
theorem stale_supp' : (CFG.Cyclic.Versioning.registers staleR).filter (fun reg => decide (reg ≠ N 10)) =
    regs.map Prod.fst := stale_supp
theorem write_typed' : argsTypedD writeR exits regs ptys exitD (fun _ => none) = true := write_typed
theorem stale_typed' : argsTypedD staleR exits regs ptys exitD (fun _ => none) = true := stale_typed
theorem write_inv' : liveInvD writeR regs ptys fields (fun _ => none) = true := write_inv
theorem stale_inv' : liveInvD staleR regs ptys fields (fun _ => none) = true := stale_inv
theorem writeR_accepted' :
    (compile writeR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true :=
  writeR_accepted
theorem staleR_accepted' :
    (compile staleR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true :=
  staleR_accepted
theorem writeL_accepted' : (compile (attach (liveNames fields) writeR) exits
    (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := writeL_accepted
theorem staleL_accepted' : (compile (attach (liveNames fields) staleR) exits
    (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := staleL_accepted

/-! ## With live-outs -/

/-- **The composed iff**, instantiated. -/
theorem write_stale_live_iff'
    {g : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) writeR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) staleR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) writeR) exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) staleR) exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn (liveD exits exitD fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn (liveD exits exitD fields))) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QL) (regsβ ins),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QL)),
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (ins.map Prod.fst)[i]) →
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (ins.map Prod.fst)[i]) →
        choiceObsLive false ch writeR exits (liveNames fields) store PL =
          choiceObsLive false ch staleR exits (liveNames fields) store' PL :=
  write_stale_live_iff accepted accepted' hg hg'

/-- **The silent write is observed at `X`.** -/
theorem choiceObsLive_write_ne_stale' (ch : Choice Unit QL) :
    choiceObsLive (false : Bool) ch writeR exits (liveNames fields) (upd (fun _ => .inl .unit) (N 10) (.inr .unit)) PL ≠
      choiceObsLive (false : Bool) ch staleR exits (liveNames fields) (upd (fun _ => .inl .unit) (N 10) (.inr .unit))
        PL :=
  choiceObsLive_write_ne_stale ch

/-- **With live-outs, dropping the silent write is not compiled-valid.** -/
theorem write_stale_live_invalid'
    {g : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) writeR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) staleR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) writeR) exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) staleR) exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn (liveD exits exitD fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn (liveD exits exitD fields))) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' :=
  write_stale_live_invalid accepted accepted' hg hg'

theorem write_stale_live_typed'
    {g : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) writeR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) staleR)).blocks.length
      exits.length (ins.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) writeR) exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) staleR) exits (fun i => (ins.map Prod.fst)[i]) = some g') :
    LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn (liveD exits exitD fields)) ∧
      LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn (liveD exits exitD fields)) :=
  write_stale_live_typed accepted accepted'

/-! ## With the store dropped -/

/-- **The plain compiled iff** (#8357). -/
theorem write_stale_iff'
    {g : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile writeR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile staleR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile writeR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile staleR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QL) (regsβ ins),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QL)),
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (ins.map Prod.fst)[i]) →
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (ins.map Prod.fst)[i]) →
        choiceObs false ch writeR exits store PE = choiceObs false ch staleR exits store' PE :=
  write_stale_iff accepted accepted' hg hg'

/-- **The silent write is unobservable once the store is dropped**, on every
input. -/
theorem choiceObs_write_stale' (ch : Choice Unit QL) (store store' : Reg → Value (ULift.{1} (RAtom Unit QL)))
    (hpv : store (N 10) = .inl .unit ∨ store (N 10) = .inr .unit)
    (hp : store (N 10) = store' (N 10)) (ha : store (N 7) = store' (N 7)) :
    choiceObs (false : Bool) ch writeR exits store PE = choiceObs (false : Bool) ch staleR exits store' PE :=
  choiceObs_write_stale ch store store' hpv hp ha

/-- **With the store dropped, the two programs are compiled-valid.** -/
theorem write_stale_valid'
    {g : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile writeR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile staleR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile writeR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile staleR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' :=
  write_stale_valid accepted accepted' hg hg'

theorem write_stale_typed'
    {g : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile writeR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile staleR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile writeR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile staleR exits (fun i => (ins.map Prod.fst)[i]) = some g') :
    LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD) ∧
      LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD) :=
  write_stale_typed accepted accepted'

end Silmaril.Isotope.Bridge.NamedFlat.LiveSilentExample
