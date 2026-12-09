module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Capture.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Capture.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Capture.Example

/-! # Regression: a read-only capture selects the spin or the second exit

- **Certificates hold only after specialization.**
  - `capG`'s silent row `case κ { br 1 () } { exit₁ () }` reads the
    capture. For each valuation, `cap_certified` derives the specialized
    graph equivalent to its certificate by `caseBeta` and `letBeta`:
    - `κ = inl`: `spinG`, the request then the canonical spin;
    - `κ = inr`: `exitG`, the request then a forwarding row to exit `1`.
  - `capG'` routes the capture inside its visible row, under the request.
    `cap_certified'` normalizes it there: `κ = inl` gives `qExitG`, and
    `κ = inr` gives `spinG`.
- **The converse** (`cap_iff'`) is instantiated. Every hypothesis is
  discharged, with per-valuation certificates.
- **Rejection** (`cap_invalid'`). At `κ = inl`:
  - after `query(inl ())` answered `inl ()`, `capG` spins and records no
    exit;
  - `capG'` records an exit, through the second ordered exit.

  The observations move to the certificates by #7975's per-valuation bridge
  and soundness.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CaptureExample

open ForwardExample (QOp exitD)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)
local notation "RT" => Tree (Event QOp (RAtom Unit QOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit QOp))
local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty Unit))

/-- Every specialization of `capG` is derivably a classification certificate. -/
theorem cap_certified (ρ : BoundEnv (CVal Unit QOp) capβ) :
    ∃ C : ClassCert Unit QOp (false : Bool) exitD, LetIter.LocallyNameless.Equiv (false : Bool) Γ₀ BoundCtx.nil
      (graphTm (capG.bsubst (valσ capβ ρ)) capR) (graphTm C.g C.R) PE := ⟨_, capHC ρ⟩

/-- Every specialization of `capG'` is derivably a classification certificate. -/
theorem cap_certified' (ρ : BoundEnv (CVal Unit QOp) capβ) :
    ∃ C : ClassCert Unit QOp (false : Bool) exitD, LetIter.LocallyNameless.Equiv (false : Bool) Γ₀ BoundCtx.nil
      (graphTm (capG'.bsubst (valσ capβ ρ)) capR) (graphTm C.g C.R) PE := ⟨_, capHC' ρ⟩

theorem cap_iff' :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase capW.typed) (FiniteCFG.HasType.erase capW'.typed) ↔
      ∀ ch, ChoiceTotal false ch → ∀ ρ : BoundEnv (CVal Unit QOp) capβ,
        obs PE ((region (choicePrimitive false ch) (encEnv ρ) capG.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) =
          obs PE ((region (choicePrimitive false ch) (encEnv ρ) capG'.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) := cap_iff

/-- **The capture-selected spin is distinguished from the second exit.** -/
theorem cap_invalid' :
    ¬ RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase capW.typed)
      (FiniteCFG.HasType.erase capW'.typed) := cap_invalid

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CaptureExample
