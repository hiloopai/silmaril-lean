module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Flat.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Flat.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Effect.Thms

/-! # Proofs for ranked flat tables with an unreachable cycle -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.FlatExample

open LetCase.LocallyNameless (AbortEquiv Derivation Equiv HasType Refinement Tm)
open LetCase.Structural.Reply (Γ₀)
open LetCase.Structural.Finite.Stop.PureAtom (PureInhabited)
open LetCase.Structural.Finite.Stop.PureAtom.EffectExample (EOp oneAtom nest12 nest21 bind12 bind21)

theorem whole_unranked_proof : Positional.Rank.check (localTargets jump12) = false := by decide +kernel

theorem term12_proof :
    (compileReachable w12 r12).toLetCase.1 = .let₁ (.op .k2 (.bv 0)) (.inl (.op .k1 (.bv 0))) := by
  with_unfolding_all rfl

theorem term21_proof :
    (compileReachable w21 r21).toLetCase.1 = .let₁ (.op .k1 (.bv 0)) (.inl (.op .k2 (.bv 0))) := by
  with_unfolding_all rfl

theorem termS_proof :
    (compileReachable ws rs).toLetCase.1 = .let₁ (.op .k2 (.bv 0)) (.inl (.op .k1 (.bv 0))) := by
  with_unfolding_all rfl

theorem pureInhabited_proof : PureInhabited (α := Unit) (Φ := EOp) false := by
  intro f hf
  cases f with
  | s => exact ⟨.inl .unit⟩
  | k1 => exact absurd hf (fun h => by cases h)
  | k2 => exact absurd hf (fun h => by cases h)

theorem valid_proof : (entryEndpoint w12 r12).ValidAt false (entryEndpoint ws rs) := by
  refine entryEndpoint_validAt_of_abortEquiv w12 r12 ws rs ?_
  rw [term12_proof.trans termS_proof.symm]
  exact Refinement.refl (compileReachable ws rs).toLetCase.2.toHasType

abbrev O : Ty Unit := .coprod B .empty

/-- `let y = a in inl b` is natively `inl (let y = a in b)`. -/
theorem let_inl {a : LetCase.LocallyNameless.Tm Empty EOp 1} {b : LetCase.LocallyNameless.Tm Empty EOp 2} (ha : HasType EOp Γ₀ oneAtom a B)
    (hb : HasType EOp Γ₀ (oneAtom.snoc B) b B) :
    Equiv (false : Bool) Γ₀ oneAtom (.let₁ a (.inl b)) (.inl (.let₁ a b)) O :=
  ((Equiv.let₁ (.refl ha) (LetCase.Structural.Finite.Stop.PureAtom.EExpr.inl_seq (B := .empty) hb)).trans
    (Equiv.bindLet ha hb (.inl .bv : HasType EOp Γ₀ (oneAtom.snoc B) (.inl (.bv 0)) O)).symm).trans
    (LetCase.Structural.Finite.Stop.PureAtom.EExpr.inl_seq (.let₁ ha hb)).symm

theorem abortT : HasType EOp Γ₀ (oneAtom.snoc .empty) (.abort (.bv 0)) B :=
  .abort (.bv : HasType EOp Γ₀ (oneAtom.snoc .empty) (.bv 0) .empty)

/-- Reading the single exit back out of its packed position. -/
theorem unpack {X : LetCase.LocallyNameless.Tm Empty EOp 1} (hX : HasType EOp Γ₀ oneAtom X B) :
    Equiv (false : Bool) Γ₀ oneAtom (.case (.inl X) (.bv 0) (.abort (.bv 0))) X B :=
  (Equiv.caseBetaL hX .bv abortT).trans (Equiv.letEta hX)

theorem nest21_bind : Equiv (false : Bool) Γ₀ oneAtom nest21 bind21 B :=
  (Equiv.letEta (.op (.op .bv))).symm.trans
    ((Equiv.bindOp (.op .bv) (.bv : HasType EOp Γ₀ (oneAtom.snoc B) (.bv 0) _)).trans
      (Equiv.let₁ (.refl (.op .bv)) (Equiv.letEta (.op .bv))))

theorem not_valid_proof : ¬ (entryEndpoint w12 r12).ValidAt false (entryEndpoint w21 r21) := by
  intro h
  have e := (entryEndpoint_validAt_iff pureInhabited_proof w12 r12 w21 r21).mp h
  rw [term12_proof, term21_proof] at e
  have h₁ : HasType EOp Γ₀ oneAtom bind12 B := .let₁ (.op .bv) (.op .bv)
  have h₂ : HasType EOp Γ₀ oneAtom bind21 B := .let₁ (.op .bv) (.op .bv)
  have packed : AbortEquiv (false : Bool) Γ₀ oneAtom (.inl bind12) (.inl bind21) O :=
    (Refinement.equiv (let_inl (.op .bv) (.op .bv)).symm).trans (e.trans (.equiv (let_inl (.op .bv) (.op .bv))))
  have unpacked : AbortEquiv (false : Bool) Γ₀ oneAtom bind12 bind21 B :=
    (Refinement.equiv (unpack h₁).symm).trans ((Refinement.case packed (Refinement.refl .bv)
      (Refinement.refl abortT)).trans (.equiv (unpack h₂)))
  exact LetCase.Structural.Finite.Stop.PureAtom.EffectExample.order_separates_native
    ((Refinement.equiv LetCase.Structural.Finite.Stop.PureAtom.EffectExample.nest12_bind).trans
      (unpacked.trans (.equiv nest21_bind.symm)))

theorem runs_proof : LetCase.Structural.Finite.Stop.PureAtom.ChoiceRuns (false : Bool)
    (compileReachable w12 r12).toLetCase.2 (compileReachable ws rs).toLetCase.2 :=
  (entryEndpoint_validAt_iff_choiceRuns pureInhabited_proof w12 r12 ws rs).mp valid_proof

theorem not_runs_proof : ¬ LetCase.Structural.Finite.Stop.PureAtom.ChoiceRuns (false : Bool)
    (compileReachable w12 r12).toLetCase.2 (compileReachable w21 r21).toLetCase.2 :=
  fun h => not_valid_proof ((entryEndpoint_validAt_iff_choiceRuns pureInhabited_proof w12 r12 w21 r21).mpr h)

open LetCase.Structural.Finite.Stop.PureAtom (Choice ChoiceTotal Separated CVal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (choicePrimitive obs encEnv RAtom)
open Silmaril.Isotope.Semantics (BoundEnv)
open LambdaSSA.Semantics.Interaction (Event region)

theorem raw_agree_proof : ∀ ch : Choice Unit EOp, ChoiceTotal (false : Bool) ch →
    ∀ ρ : BoundEnv (CVal Unit EOp) oneAtom, Separated ρ →
      obs (Region.packedExitType (List.ofFn (fun _ : Fin 1 => B)))
        ((region (choicePrimitive (false : Bool) ch) (encEnv ρ) jump12.erase >>= fun out =>
          pure (Region.packedExitValue out.1 out.2) :
            Silmaril.Elgot.ITree.Tree (Event EOp (RAtom Unit EOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit EOp)))) =
      obs (Region.packedExitType (List.ofFn (fun _ : Fin 1 => B)))
        ((region (choicePrimitive (false : Bool) ch) (encEnv ρ) straight12.erase >>= fun out =>
          pure (Region.packedExitValue out.1 out.2) :
            Silmaril.Elgot.ITree.Tree (Event EOp (RAtom Unit EOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit EOp)))) :=
  (entryEndpoint_validAt_iff_obs pureInhabited_proof w12 r12 ws rs).mp valid_proof

theorem raw_disagree_proof : ¬ ∀ ch : Choice Unit EOp, ChoiceTotal (false : Bool) ch →
    ∀ ρ : BoundEnv (CVal Unit EOp) oneAtom, Separated ρ →
      obs (Region.packedExitType (List.ofFn (fun _ : Fin 1 => B)))
        ((region (choicePrimitive (false : Bool) ch) (encEnv ρ) jump12.erase >>= fun out =>
          pure (Region.packedExitValue out.1 out.2) :
            Silmaril.Elgot.ITree.Tree (Event EOp (RAtom Unit EOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit EOp)))) =
      obs (Region.packedExitType (List.ofFn (fun _ : Fin 1 => B)))
        ((region (choicePrimitive (false : Bool) ch) (encEnv ρ) jump21.erase >>= fun out =>
          pure (Region.packedExitValue out.1 out.2) :
            Silmaril.Elgot.ITree.Tree (Event EOp (RAtom Unit EOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit EOp)))) :=
  fun h => not_valid_proof ((entryEndpoint_validAt_iff_obs pureInhabited_proof w12 r12 w21 r21).mpr h)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.FlatExample
