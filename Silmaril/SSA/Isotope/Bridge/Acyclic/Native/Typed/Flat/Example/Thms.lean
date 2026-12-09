module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Flat.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Flat.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Typed.Flat.Example

/-! # Ranked flat tables with an unreachable cycle

- `jump12_entry_ranked`, `jump12_whole_unranked`: the entry (jumping to
  row `1`) passes the reachable rank check; the whole table, whose row `0`
  is a self-loop, does not.
- `jump12_term`, `jump21_term`, `straight12_term`: the compiled LetCase of
  each table, computed from the actual rows.
- `jump12_tree`: the compiled LetCase runs as the original erased
  `jump12`, at every raw primitive interpretation.
- `jump12_valid`: the jump through row `1` is valid against the straight
  table at the compiled endpoints (soundness of their equal compiled terms).
- `jump12_not_valid`: swapping the two requests is not valid (through
  `entryEndpoint_validAt_iff` and `EffectExample.order_separates_native`).
- `jump12_runs`, `jump12_not_runs`: the same two facts as typed observations
  of the compiled derivations in the admissible choice models
  (`entryEndpoint_validAt_iff_choiceRuns`).
- `jump12_raw_agree`, `jump12_raw_disagree`: the same two facts as typed
  finite histories of the original erased flat programs under the
  choice-induced raw primitives (`entryEndpoint_validAt_iff_obs`).
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.FlatExample

open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction
open Morphism.CaseSSA (erase)

theorem jump12_entry_ranked : entryCheck jump12 = true := r12

theorem jump12_whole_unranked : Positional.Rank.check (localTargets jump12) = false := whole_unranked_proof

theorem jump12_term :
    (compileReachable w12 r12).toLetCase.1 = .let₁ (.op .k2 (.bv 0)) (.inl (.op .k1 (.bv 0))) :=
  term12_proof

theorem jump21_term :
    (compileReachable w21 r21).toLetCase.1 = .let₁ (.op .k1 (.bv 0)) (.inl (.op .k2 (.bv 0))) :=
  term21_proof

theorem straight12_term :
    (compileReachable ws rs).toLetCase.1 = .let₁ (.op .k2 (.bv 0)) (.inl (.op .k1 (.bv 0))) :=
  termS_proof

theorem jump12_tree {Events : Type → Type} {α : Type} (raw : Primitive Events LetCase.Structural.Finite.Stop.PureAtom.EffectExample.EOp α)
    (env : Env α) :
    term raw env (erase (compileReachable w12 r12).toLetCase.1) =
      (region raw env jump12.erase >>= fun out => pure (Region.packedExitValue out.1 out.2)) :=
  (entryEndpoint_tree raw w12 r12 env).2

theorem jump12_valid : (entryEndpoint w12 r12).ValidAt false (entryEndpoint ws rs) := valid_proof

theorem jump12_not_valid : ¬ (entryEndpoint w12 r12).ValidAt false (entryEndpoint w21 r21) := not_valid_proof

theorem jump12_runs : LetCase.Structural.Finite.Stop.PureAtom.ChoiceRuns (false : Bool)
    (compileReachable w12 r12).toLetCase.2 (compileReachable ws rs).toLetCase.2 := runs_proof

theorem jump12_not_runs : ¬ LetCase.Structural.Finite.Stop.PureAtom.ChoiceRuns (false : Bool)
    (compileReachable w12 r12).toLetCase.2 (compileReachable w21 r21).toLetCase.2 := not_runs_proof

open LetCase.Structural.Finite.Stop.PureAtom (Choice ChoiceTotal Separated CVal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (choicePrimitive obs encEnv RAtom)
open Silmaril.Isotope.Semantics (BoundEnv)
open LambdaSSA.Semantics.Interaction (Event region)
open LetCase.Structural.Finite.Stop.PureAtom.EffectExample (EOp oneAtom)

theorem jump12_raw_agree : ∀ ch : Choice Unit EOp, ChoiceTotal (false : Bool) ch →
    ∀ ρ : BoundEnv (CVal Unit EOp) oneAtom, Separated ρ →
      obs (Region.packedExitType (List.ofFn (fun _ : Fin 1 => B)))
        ((region (choicePrimitive (false : Bool) ch) (encEnv ρ) jump12.erase >>= fun out =>
          pure (Region.packedExitValue out.1 out.2) :
            Silmaril.Elgot.ITree.Tree (Event EOp (RAtom Unit EOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit EOp)))) =
      obs (Region.packedExitType (List.ofFn (fun _ : Fin 1 => B)))
        ((region (choicePrimitive (false : Bool) ch) (encEnv ρ) straight12.erase >>= fun out =>
          pure (Region.packedExitValue out.1 out.2) :
            Silmaril.Elgot.ITree.Tree (Event EOp (RAtom Unit EOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit EOp)))) :=
  raw_agree_proof

theorem jump12_raw_disagree : ¬ ∀ ch : Choice Unit EOp, ChoiceTotal (false : Bool) ch →
    ∀ ρ : BoundEnv (CVal Unit EOp) oneAtom, Separated ρ →
      obs (Region.packedExitType (List.ofFn (fun _ : Fin 1 => B)))
        ((region (choicePrimitive (false : Bool) ch) (encEnv ρ) jump12.erase >>= fun out =>
          pure (Region.packedExitValue out.1 out.2) :
            Silmaril.Elgot.ITree.Tree (Event EOp (RAtom Unit EOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit EOp)))) =
      obs (Region.packedExitType (List.ofFn (fun _ : Fin 1 => B)))
        ((region (choicePrimitive (false : Bool) ch) (encEnv ρ) jump21.erase >>= fun out =>
          pure (Region.packedExitValue out.1 out.2) :
            Silmaril.Elgot.ITree.Tree (Event EOp (RAtom Unit EOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit EOp)))) :=
  raw_disagree_proof

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.FlatExample
