module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LivePerm.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LivePerm.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LivePerm.Example

/-! # Regression: attachment reverses the register support

**The reversal is genuine.**
- The sources' support is `a, b` (`perm_supp'`, `wrong_supp'`).
- The live-out table's support is `b, a` (`perm_suppA'`).
- So #8365's same-layout premise fails (`perm_not_same_layout'`).
- The explicit position maps swap slots `0` and `1` in both directions
  (`perm_positions'`).

**The fragment and typing.**
- `permL'`, `wrongL'`: ranked silent entry `S0`, with per-exit live-outs.
- Both sources are typed in their own layout `a, b` and meet the exit
  invariant (`perm_typed'`, `perm_inv'`, …).
- The live-out table is typed in layout `b, a` by the transport
  (`perm_attach_typed'`).
- The exit signature is the declared one, independent of the layout
  (`liveD_eq'`).

**Detection.**
- `perm_wrong_iff'`: the iff, with entry packets in the source layout
  `p, a, b`.
- `choiceObsLive_perm_ne_wrong'`: start from `p = inr ()`, `a = inl ()`,
  `b = inr ()`. Both runs leave through `X` without a request. `permR`
  exposes `b = inr ()`; `wrongR`, which swapped `a` and `b`, exposes
  `b = inl ()`.
- `perm_wrong_invalid'`: the wrongly permuted register is detected, so the
  pair is not compiled-valid. The typings exist (`perm_wrong_typed'`).
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.LivePermExample

open Silmaril.SSA.LambdaRTL
open CFG.Cyclic.LiveOut (attach)
open LambdaSSA.Acyclic.FlatLetCase
open ObserveExample (N)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)
local notation "PL" => packedExitType (List.ofFn (liveD exits exitD fields))

theorem perm_supp' : (CFG.Cyclic.Versioning.registers permR).filter (fun reg => decide (reg ≠ N 10)) =
    regsS.map Prod.fst := perm_supp
theorem wrong_supp' : (CFG.Cyclic.Versioning.registers wrongR).filter (fun reg => decide (reg ≠ N 10)) =
    regsS.map Prod.fst := wrong_supp
theorem perm_suppA' : (CFG.Cyclic.Versioning.registers (attach (liveNames fields) permR)).filter
    (fun reg => decide (reg ≠ N 10)) = regs.map Prod.fst := perm_suppA
theorem perm_not_same_layout' :
    (CFG.Cyclic.Versioning.registers permR).filter (fun reg => decide (reg ≠ N 10)) ≠ regs.map Prod.fst :=
  perm_not_same_layout
theorem regs_perm' : regsS.Perm regs := regs_perm

theorem perm_positions' :
    (permIdx regs regsS (fun _ hx => (List.Perm.swap _ _ _ : regsS.Perm regs).mem_iff.mpr hx) ⟨0, by decide⟩).val = 1 ∧
      (permIdx regs regsS (fun _ hx => (List.Perm.swap _ _ _ : regsS.Perm regs).mem_iff.mpr hx) ⟨1, by decide⟩).val = 0 ∧
      (permIdx regsS regs (fun _ hx => (List.Perm.swap _ _ _ : regsS.Perm regs).mem_iff.mp hx) ⟨0, by decide⟩).val = 1 ∧
      (permIdx regsS regs (fun _ hx => (List.Perm.swap _ _ _ : regsS.Perm regs).mem_iff.mp hx) ⟨1, by decide⟩).val = 0 :=
  perm_positions

def permL' : LiveSilentSource Reg Reg QP permR regs (N 10) rank entryRows (liveNames fields) := permL
def wrongL' : LiveSilentSource Reg Reg QP wrongR regs (N 10) rank entryRows (liveNames fields) := wrongL

theorem perm_typed' : argsTypedD permR exits regsS ptys exitD (fun _ => none) = true := perm_typed
theorem wrong_typed' : argsTypedD wrongR exits regsS ptys exitD (fun _ => none) = true := wrong_typed
theorem perm_inv' : liveInvD permR regsS ptys fields (fun _ => none) = true := perm_inv
theorem wrong_inv' : liveInvD wrongR regsS ptys fields (fun _ => none) = true := wrong_inv
theorem perm_attach_typed' :
    argsTypedD (attach (liveNames fields) permR) exits regs ptys (liveD exits exitD fields) (fun _ => none) = true :=
  perm_attach_typed
theorem liveD_eq' : List.ofFn (liveD exits exitD fields) =
    [.product UU (.product UU .unit), .product UU (.product UU .unit)] := liveD_eq
theorem permR_accepted' : (compile (attach (liveNames fields) permR) exits
    (fun i : Fin ((entryIns (N 10) UU regs).map Prod.fst).length => ((entryIns (N 10) UU regs).map Prod.fst)[i])).isSome =
      true := permR_accepted
theorem wrongR_accepted' : (compile (attach (liveNames fields) wrongR) exits
    (fun i : Fin ((entryIns (N 10) UU regs).map Prod.fst).length => ((entryIns (N 10) UU regs).map Prod.fst)[i])).isSome =
      true := wrongR_accepted

/-- **The composed iff, with entry packets in the source layout.** -/
theorem perm_wrong_iff'
    {g : LambdaSSA.FiniteCFG QP (CFG.Cyclic.Versioning.compile (attach (liveNames fields) permR)).blocks.length
      exits.length (insA.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QP (CFG.Cyclic.Versioning.compile (attach (liveNames fields) wrongR)).blocks.length
      exits.length (insA.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) permR) exits (fun i => (insA.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) wrongR) exits (fun i => (insA.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ insA).toList g.erase (List.ofFn (liveD exits exitD fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ insA).toList g'.erase (List.ofFn (liveD exits exitD fields))) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QP) (regsβ insS),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QP)),
        StoreMatches insS ρ store → StoreMatches insS ρ store' →
        choiceObsLive false ch permR exits (liveNames fields) store PL =
          choiceObsLive false ch wrongR exits (liveNames fields) store' PL :=
  perm_wrong_iff accepted accepted' hg hg'

/-- **The wrongly permuted register is observed at `X`.** -/
theorem choiceObsLive_perm_ne_wrong' (ch : Choice Unit QP) :
    choiceObsLive (false : Bool) ch permR exits (liveNames fields)
        (upd (upd (fun _ => .inl .unit) (N 10) (.inr .unit)) (N 8) (.inr .unit)) PL ≠
      choiceObsLive (false : Bool) ch wrongR exits (liveNames fields)
        (upd (upd (fun _ => .inl .unit) (N 10) (.inr .unit)) (N 8) (.inr .unit)) PL :=
  choiceObsLive_perm_ne_wrong ch

/-- **The wrongly permuted register is detected.** -/
theorem perm_wrong_invalid'
    {g : LambdaSSA.FiniteCFG QP (CFG.Cyclic.Versioning.compile (attach (liveNames fields) permR)).blocks.length
      exits.length (insA.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QP (CFG.Cyclic.Versioning.compile (attach (liveNames fields) wrongR)).blocks.length
      exits.length (insA.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) permR) exits (fun i => (insA.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) wrongR) exits (fun i => (insA.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ insA).toList g.erase (List.ofFn (liveD exits exitD fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ insA).toList g'.erase (List.ofFn (liveD exits exitD fields))) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' :=
  perm_wrong_invalid accepted accepted' hg hg'

theorem perm_wrong_typed'
    {g : LambdaSSA.FiniteCFG QP (CFG.Cyclic.Versioning.compile (attach (liveNames fields) permR)).blocks.length
      exits.length (insA.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QP (CFG.Cyclic.Versioning.compile (attach (liveNames fields) wrongR)).blocks.length
      exits.length (insA.map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) permR) exits (fun i => (insA.map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) wrongR) exits (fun i => (insA.map Prod.fst)[i]) = some g') :
    LambdaSSA.Region.HasType (regsβ insA).toList g.erase (List.ofFn (liveD exits exitD fields)) ∧
      LambdaSSA.Region.HasType (regsβ insA).toList g'.erase (List.ofFn (liveD exits exitD fields)) :=
  perm_wrong_typed accepted accepted'

end Silmaril.Isotope.Bridge.NamedFlat.LivePermExample
