module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Spin.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Spin.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Spin.Example

/-! # Regressions: branch to a canonical spin

`cycFinal` is #8156's classified program: `r := query(inr ())`, then the
canonical spin on `inl`, or exit `1` on `inr`. Its rows are in the
syntactic fragment: a one-request row and a canonical spin `br 1 ()`
(`cyc_rows'`).

- `cyc_opL_iff'`: the converse with a spin, instantiated against `opL`, which is the
  same program with operand `inl ()`. Every hypothesis is discharged on the
  actual graphs.
- `cyc_opL_invalid'`: the pair is rejected. The pending first request is
  observed with its operand (`cyc_obs_pending'`), so a prefix that reaches
  the spin after a different operand is not identified.
- `spin_obs'`: a program that enters the spin at once observes nothing.
  `cyc_spin_invalid'`: a pending request followed by divergence is not
  silent divergence.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SpinExample

open ForwardExample (QOp exitD)
open ClassifyExample (cycFinal)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CCall CEvent Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)
local notation "RT" => Tree (Event QOp (RAtom Unit QOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit QOp))

theorem cyc_rows' : SpinRowsSyn cycFinal rowSilent := cyc_rows

theorem cyc_opL_iff' :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase cycW'.typed) (FiniteCFG.HasType.erase opLW.typed) ↔
      ∀ ch, ChoiceTotal false ch →
        obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
            cycFinal.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
          obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
            opL.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := cyc_opL_iff

/-- **A different operand before the branch to the spin is rejected.** -/
theorem cyc_opL_invalid' :
    ¬ RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase cycW'.typed)
      (FiniteCFG.HasType.erase opLW.typed) := cyc_opL_invalid

theorem cyc_obs_pending' (ch : Choice Unit QOp) :
    ((Except.error ⟨QOp.query, argR⟩, 1) : Except (CCall Unit QOp) (CVal Unit QOp PE) × FreeMonoid (CEvent Unit QOp)) ∈
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        cycFinal.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := cyc_obs_pending ch

theorem spin_obs' (ch : Choice Unit QOp) :
    obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
      spinNow.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) = ∅ := spin_obs ch

/-- **A pending request followed by divergence is not silent divergence.** -/
theorem cyc_spin_invalid' :
    ¬ RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase cycW'.typed)
      (FiniteCFG.HasType.erase spinW.typed) := cyc_spin_invalid

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SpinExample
