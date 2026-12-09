module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Prune.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Prune.Pipeline.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Expand.Example.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Delete.Example.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Prune.Example

/-! # Regression: expansion, normalization, classification, pruning, converse

- **Pruned exactly.**
  - `norm_pruned_erase'`: #8152's `escNorm` classifies and prunes to
    `escP`. Its rows are the visible request and the spin. The `inl` reply
    leaves through exit `1`, the second ordered exit, and the `inr` reply
    enters the spin.
  - `normX_pruned_erase'`: `escNormX`, in which nothing diverges, prunes to
    the one-row `escPX` with no spin row.
- **The converse, end to end.**
  - `norm_x_iff'`: `Witness.regionValidity_iff_obs_classified` on
    `escNorm` and `escNormX`, with every hypothesis checked on the actual
    tables.
  - `esc_x_iff'`: the same for the state-dependent original `escG` (#8152),
    through its expansion and normalization derivations.
- **A branch to the spin is distinguished.** After `query(inl ())`
  answered `inr ()`:
  - `escNorm` never exits with one event (`norm_no_exit'`);
  - `escNormX` exits through exit `0` (`normX_exit'`).

  So `escG` is not valid against `escNormX` (`esc_x_invalid'`). The
  observations are computed on the pruned tables and transported by
  soundness.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.PruneExample

open ForwardExample (QOp exitD)
open ExpandExample (escG escW escNorm normW normSilent norm_fwd')
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CCall CEvent Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)
local notation "RT" => Tree (Event QOp (RAtom Unit QOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit QOp))

theorem norm_spin' : ∀ c, diverges escNorm normSilent c = true → diverges escNorm normSilent 2 = true :=
  norm_spin

theorem normX_fwd' : SilentFwd escNormX ExpandExample.expR normSilent := normX_fwd

theorem normX_spin' : ∀ c, diverges escNormX normSilent c = true → diverges escNormX normSilent 1 = true :=
  normX_spin

theorem norm_pruned_erase' : (escNorm.pruned normSilent 2 norm_fwd' norm_spin').erase = escP.erase :=
  norm_pruned_erase

theorem normX_pruned_erase' : (escNormX.pruned normSilent 1 normX_fwd' normX_spin').erase = escPX.erase :=
  normX_pruned_erase

theorem norm_no_exit' (ch : Choice Unit QOp) (b : CVal Unit QOp PE) :
    ((Except.ok b, FreeMonoid.of eR) : Except (CCall Unit QOp) (CVal Unit QOp PE) × FreeMonoid (CEvent Unit QOp)) ∉
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        escNorm.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := norm_no_exit ch b

theorem normX_exit' (ch : Choice Unit QOp) :
    ((Except.ok exit0, FreeMonoid.of eR) : Except (CCall Unit QOp) (CVal Unit QOp PE) × FreeMonoid (CEvent Unit QOp)) ∈
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        escNormX.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := normX_exit ch

theorem norm_x_iff' :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase normW.typed)
        (FiniteCFG.HasType.erase normXW.typed) ↔ ∀ ch, ChoiceTotal false ch →
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
          escNorm.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
        obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
          escNormX.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := norm_x_iff

theorem esc_x_iff' :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase escW.typed)
        (FiniteCFG.HasType.erase normXW.typed) ↔ ∀ ch, ChoiceTotal false ch →
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
          escG.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
        obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
          escNormX.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := esc_x_iff

/-- **A branch to the spin is distinguished from an exit.** -/
theorem esc_x_invalid' :
    ¬ RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase escW.typed)
      (FiniteCFG.HasType.erase normXW.typed) := esc_x_invalid

/-- A unit jump to a row runs purely to a next state. -/
theorem mrun_unitJump_local' {n m : Nat} {γ : BoundCtx (Ty Unit) m} (R : Fin n → Ty Unit) (t : Fin (n + 2))
    (h : SSA.FiniteSum.append R exitD t = (.unit : Ty Unit)) (ht : t.val < n)
    (M : Isotope.Semantics.InstructionModel (CVal Unit QOp) QOp (LetCase.Structural.Finite.Stop.PureAtom.CObs Unit QOp))
    (ρ : Isotope.Semantics.BoundEnv (CVal Unit QOp) γ) :
    ∃ s, LetCase.Structural.Finite.Stop.PureAtom.mrun M (ClassifyExample.unitJump (γ := γ) R t h).letD ρ =
      pure (Sum.inr s) :=
  mrun_unitJump_local R t h ht M ρ

/-- A unit jump to an ordered exit runs purely to an exit value. -/
theorem mrun_unitJump_exit' {n m : Nat} {γ : BoundCtx (Ty Unit) m} (R : Fin n → Ty Unit) (t : Fin (n + 2))
    (h : SSA.FiniteSum.append R exitD t = (.unit : Ty Unit)) (ht : ¬ t.val < n)
    (M : Isotope.Semantics.InstructionModel (CVal Unit QOp) QOp (LetCase.Structural.Finite.Stop.PureAtom.CObs Unit QOp))
    (ρ : Isotope.Semantics.BoundEnv (CVal Unit QOp) γ) :
    ∃ b, LetCase.Structural.Finite.Stop.PureAtom.mrun M (ClassifyExample.unitJump (γ := γ) R t h).letD ρ =
      pure (Sum.inl b) := by
  obtain ⟨A, hA, v, hv⟩ := mrun_unitJump_exit R t h ht M ρ
  exact ⟨_, hv⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.PruneExample
