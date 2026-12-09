module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Live.Inv.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Live.Thms

/-! # Proofs: two exits with different selections, and a rebound register -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.LiveInvExample

open Silmaril.SSA.LambdaRTL
open CFG.Cyclic.LiveOut (attach)
open ObserveExample (N)
open LiveExample (Reg QL)

def multiS : LiveSource Reg Reg QL multiR regs (N 10) (liveNames fields) where
  hone := by decide
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  entryLabel := N 0
  entryBlock := multiBlock
  hentry := rfl
  hlookup := rfl

def okS : LiveSource Reg Reg QL okR regs (N 10) (liveNames fields) where
  hone := by decide
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  entryLabel := N 0
  entryBlock := okBlock
  hentry := rfl
  hlookup := rfl

/-- The three sources are typed at the original signature: rebinding `a` to
`()` is an ordinary write. -/
theorem multi_src_typed : argsTypedD multiR exits regs ptys exitD (fun _ => none) = true := by decide
theorem wrong_src_typed : argsTypedD wrongR exits regs ptys exitD (fun _ => none) = true := by decide
theorem ok_src_typed : argsTypedD okR exits regs ptys exitD (fun _ => none) = true := by decide

/-- **The exit invariant**: `multiR` meets it at both exits, `okR` at `Y`. -/
theorem multi_inv : liveInvD multiR regs ptys fields (fun _ => none) = true := by decide
theorem ok_inv : liveInvD okR regs ptys fields (fun _ => none) = true := by decide

/-- **The wrong type before an observing exit is rejected**: at `X`, the
selected `a` is a `unit`. -/
theorem wrong_inv_rejected : liveInvD wrongR regs ptys fields (fun _ => none) = false := by decide

/-- The rejection is not conservative here: the live-out table itself does
not type at the exposed signature. -/
theorem wrong_attach_untyped :
    argsTypedD (attach (liveNames fields) wrongR) exits regs ptys (liveD exits exitD fields) (fun _ => none) =
      false := by decide

/-- **Two exits with different selections**: the live-out table types at
`unit × ((unit + unit) × unit)` for both `X` and `Y`, derived from the
source. -/
theorem multi_typed :
    argsTypedD (attach (liveNames fields) multiR) exits regs ptys (liveD exits exitD fields) (fun _ => none) =
      true :=
  multiS.attach_typed' (by decide) multi_src_typed multi_inv

/-- **The irrelevant rebinding is accepted**: `Y` does not observe `a`. -/
theorem ok_typed :
    argsTypedD (attach (liveNames fields) okR) exits regs ptys (liveD exits exitD fields) (fun _ => none) = true :=
  okS.attach_typed' (by decide) ok_src_typed ok_inv

open LambdaSSA.Acyclic.FlatLetCase (RepairedRegionValidity)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

theorem ql_visible : ∀ f : QL, ¬ IsPure false f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

/-- **The compiled iff for two exits with different selections**, from the
source certificates: `multiR` against `okR`, observing `a` at `X` and `b` at
`Y`. -/
theorem multi_ok_iff
    {g : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) multiR)).blocks.length
      exits.length ((entryIns (N 10) UU regs).map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) okR)).blocks.length
      exits.length ((entryIns (N 10) UU regs).map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) multiR) exits
      (fun i => ((entryIns (N 10) UU regs).map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) okR) exits
      (fun i => ((entryIns (N 10) UU regs).map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ (entryIns (N 10) UU regs)).toList g.erase
      (List.ofFn (liveD exits exitD fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ (entryIns (N 10) UU regs)).toList g'.erase
      (List.ofFn (liveD exits exitD fields))) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QL) (regsβ (entryIns (N 10) UU regs)),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QL)),
        (∀ i : Fin ((entryIns (N 10) UU regs).map Prod.fst).length,
          (encEnv ρ i.val).map ULift.up = store ((entryIns (N 10) UU regs).map Prod.fst)[i]) →
        (∀ i : Fin ((entryIns (N 10) UU regs).map Prod.fst).length,
          (encEnv ρ i.val).map ULift.up = store' ((entryIns (N 10) UU regs).map Prod.fst)[i]) →
        choiceObsLive false ch multiR exits (liveNames fields) store
            (packedExitType (List.ofFn (liveD exits exitD fields))) =
          choiceObsLive false ch okR exits (liveNames fields) store'
            (packedExitType (List.ofFn (liveD exits exitD fields))) :=
  LiveSource.compiledRegionValidity_iff_choiceObsLive_src ql_visible fields multiS okS (by decide) (by decide)
    (by decide) UU rfl rfl _ _ (by decide) (by decide) multi_src_typed ok_src_typed multi_inv ok_inv accepted
    accepted' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat.LiveInvExample
