module

public import Silmaril.SSA.NativeEquations.Decisions.Terms
public import Silmaril.SSA.LexEquations.Region.Thms
import Silmaril.Proofs.SSA.NativeEquations.DecisionTrees

/-! # The erased native dispatcher implements the same recursive decision -/

public section

namespace SSA.NativeEquations.Decisions.Proofs

open Silmaril.Isotope
open LambdaSSA LambdaSSA.Semantics
open LambdaSSA.Semantics.Interaction.Typed (AtomValues typeModel EncodesEnv)
open LetIter.ProofRelevant.Semantics (InstructionModel)
open Silmaril.Isotope.Semantics (encodeValue)

attribute [local instance] types effects typeModel

variable {E : Type}

private theorem tests_typed (b : Body E) (Γ : List (Silmaril.Ty Empty)) :
    LambdaSSA.Tm.HasType Γ (regionTests b) Bit := by
  induction b generalizing Γ with
  | leaf bit =>
    cases bit
    · exact .inl .unit
    · exact .inr .unit
  | node e l r il ir => exact .case (.op .unit) (il _) (ir _)

theorem region_typed (b : Body E) : Region.HasType [] (region b) [U] :=
  .let₁ .unit (.cfg (fun _ => U) (.br rfl (.var rfl)) fun _ =>
    .case (.let₁ (.op .unit) (tests_typed b _)) (.br rfl (.var rfl)) (.br rfl (.var rfl)))

open LexEquations

private theorem tests_fits (b : Body E) {Γ : SSA.Ctx (sig E)} :
    Fragment.paper.fits (tests (Γ := Γ) b) := by
  induction b generalizing Γ with
  | leaf bit => cases bit <;> trivial
  | node e l r il ir => exact ⟨⟨(by intro h; cases h), trivial⟩, il, ir⟩

theorem isPaper (b : Body E) : IsPaper (lexical b) := by
  refine ⟨trivial, trivial, ?_⟩
  intro A i
  cases i with
  | s i => cases i
  | z =>
    refine ⟨(Fragment.fits_ren .paper (step b) _).mpr ?_, trivial, trivial⟩
    exact ⟨⟨(by intro h; cases h), trivial⟩, tests_fits b⟩

local instance : AtomValues Empty := ⟨Empty.elim⟩

local notation "V" => AtomValues.carrier (κ := Empty)
local notation "val" => Value (Sigma V)
local notation "done" => (Value.inl Value.unit : val)
local notation "again" => (Value.inr Value.unit : val)

private noncomputable instance : InstructionModel (Option E) (Silmaril.Ty Empty) Bool (C E) where
  denote f _ := Tree.node f Tree.ret
  denotePure _ h := nomatch h
  denote_pure _ h := nomatch h

private theorem compatible (f : Option E) (x : Silmaril.Ty.denote V (Silmaril.instrSrc f)) :
    raw f (encodeValue V _ x) =
      (InstructionModel.denote (τ := Silmaril.Ty Empty) (ε := Bool) (m := C E) f x >>= fun y =>
        pure (encodeValue V _ y)) := by
  change _ = Tree.bind (Tree.node (R := Reply E) f Tree.ret) (fun z => Tree.ret (encodeValue V Bit z))
  simp only [Tree.bind_node, Tree.ret_bind, raw]
  rfl

private theorem raw_tests (b : Body E) (env : Env (Sigma V)) :
    Erasure.term bad raw env (regionTests b) = expand (Tree.ret done) (Tree.ret again) b := by
  induction b generalizing env with
  | leaf bit => cases bit <;> exact Tree.ret_bind _ _
  | node e l r il ir =>
    change Tree.bind (Tree.bind (Tree.ret Value.unit) (raw (some e))) _ = _
    erw [Tree.ret_bind, raw, Tree.bind_node]
    congr 1
    funext z
    erw [Tree.ret_bind]
    cases z with
    | inl u => exact il _
    | inr u => exact ir _

private theorem raw_step (b : Body E) (env : Env (Sigma V)) :
    Erasure.term bad raw env (.let₁ (.op none .unit) (regionTests b)) =
      marked b (Tree.ret done) (Tree.ret again) := by
  change Tree.bind (Tree.bind (Tree.ret Value.unit) (raw none)) _ = _
  erw [Tree.ret_bind, raw, Tree.bind_node]
  congr 1
  funext z
  erw [Tree.ret_bind]
  exact raw_tests b _

local notation "out" => ((0, Value.unit) : Interaction.Transfer (Sigma V))
local notation "back" => ((0, Value.unit) : Interaction.BlockInput (Sigma V) 1)

private theorem raw_block (b : Body E) (env : Env (Sigma V)) :
    (Erasure.region bad bad raw env
      (.case (.let₁ (.op none .unit) (regionTests b)) (.br 1 (.var 0)) (.br 0 (.var 0))) >>=
        fun z => pure (Interaction.splitTransfer 1 z)) =
      marked b (Tree.ret (.inl out)) (Tree.ret (.inr back)) := by
  rw [Erasure.region, raw_step]
  change Tree.bind (Tree.bind (marked b _ _) _) _ = _
  erw [Tree.bind_assoc, marked_bind, Tree.ret_bind, Tree.ret_bind]
  simp only [Erasure.region, Erasure.term, pure_bind]
  change marked b (Tree.bind (Tree.ret (1, Value.unit)) _) (Tree.bind (Tree.ret out) _) = _
  erw [Tree.ret_bind, Tree.ret_bind]
  rfl

private theorem raw_region (b : Body E) (env : Env (Sigma V)) :
    Erasure.region bad bad raw env (region b) = run b out back := by
  rw [region, Erasure.region, Erasure.term, pure_bind, Erasure.region]
  simp only [raw_block]
  simp only [Erasure.region, Erasure.term, pure_bind]
  rfl

theorem evaluate_eq (b : Body E) :
    evaluate b = Tree.bind (run b () ()) (fun _ => Tree.ret (0, Value.unit)) :=
  (raw_region b _).trans (run_map b () () (fun _ => out) back).symm

theorem complete_necessary {b c : Body E} (h : Complete.Eqv [] (region b) (region c) [U]) : b = c := by
  have he : EncodesEnv (Γ := []) (κ := Empty) () (fun _ => .unit) := by
    intro i A hi
    simp [At] at hi
  have eq := complete_erasure raw bad bad compatible (region_typed b) (region_typed c) h _ _ he
  rw [raw_region, raw_region] at eq
  exact run_inj out back eq

end SSA.NativeEquations.Decisions.Proofs
