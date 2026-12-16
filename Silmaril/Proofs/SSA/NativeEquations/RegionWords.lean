module

public import Silmaril.SSA.NativeEquations.Regions.Defs
import Silmaril.Proofs.SSA.NativeEquations.Trace

/-! # The complete LambdaSSA theory sees even calls declared pure in λ_iter -/

public section

namespace SSA.NativeEquations.Words.Proofs

open Silmaril.Isotope
open LambdaSSA LambdaSSA.Semantics
open LambdaSSA.Semantics.Interaction.Typed (AtomValues typeModel EncodesEnv)
open LetIter.ProofRelevant.Semantics (InstructionModel)
open Silmaril.Isotope.Semantics (encodeValue)

attribute [local instance] types typeModel

variable {P E : Type}

private theorem calls_typed (fs : List (P ⊕ E)) (Γ : List (Silmaril.Ty Empty)) :
    LambdaSSA.Tm.HasType Γ (regionCalls fs) U := by
  induction fs generalizing Γ with
  | nil => exact .unit
  | cons f fs ih => exact .let₁ (.op .unit) (ih _)

theorem region_typed (fs : List (P ⊕ E)) (s : Bool) : Region.HasType [] (region fs s) [U] := by
  refine .let₁ (calls_typed fs []) ?_
  cases s
  · exact .br rfl (.var rfl)
  · exact .cfg (fun _ => U) (.br rfl (.var rfl)) (fun _ => .br rfl (.var rfl))

/- Complete validity does not impose primitive purity. To distinguish raw spellings
interpret *every* opcode by a node, keeping both summands distinct. -/
local instance : Silmaril.HasEff (P ⊕ E) Bool := ⟨fun _ => true⟩
local instance : AtomValues Empty := ⟨Empty.elim⟩

local notation "V" => AtomValues.carrier (κ := Empty)
local notation "M" => Tree.contMonad (Reply (P ⊕ E))
local notation "C" => Computation (P ⊕ E)

private noncomputable instance : InstructionModel (P ⊕ E) (Silmaril.Ty Empty) Bool C where
  denote f _ := Tree.node f Tree.ret
  denotePure _ h := nomatch h
  denote_pure _ h := nomatch h

private noncomputable def raw : Erasure.Primitive C (P ⊕ E) (Sigma V) :=
  fun f _ => Tree.node f fun _ => Tree.ret Value.unit

private theorem compatible (f : P ⊕ E) (x : Silmaril.Ty.denote V (Silmaril.instrSrc f)) :
    raw f (encodeValue V _ x) =
      (InstructionModel.denote (τ := Silmaril.Ty Empty) (ε := Bool) (m := C) f x >>= fun y =>
        pure (encodeValue V _ y)) := by
  change _ = Tree.bind (Tree.node f Tree.ret) (fun _ => Tree.ret Value.unit)
  simp only [Tree.bind_node, Tree.ret_bind, raw]

private noncomputable def bad {X : Type} : C X := (⊥ : Tree (Reply (P ⊕ E)) X)

private theorem raw_calls (fs : List (P ⊕ E)) (env : Env (Sigma V)) :
    Erasure.term bad raw env (regionCalls fs) = trace Value.unit false fs := by
  induction fs generalizing env with
  | nil => rfl
  | cons f fs ih =>
    change Tree.bind (Tree.bind (Tree.ret Value.unit) (raw f)) _ = _
    erw [Tree.ret_bind, raw, Tree.bind_node]
    congr 1
    funext r
    erw [Tree.ret_bind]
    exact ih _

private theorem raw_region (fs : List (P ⊕ E)) (s : Bool) (env : Env (Sigma V)) :
    Erasure.region bad bad raw env (region fs s) = trace (0, Value.unit) s fs := by
  rw [region, Erasure.region, raw_calls]
  apply trace_bind
  cases s
  · exact Tree.ret_bind _ _
  · simp only [↓reduceIte, Erasure.region, Erasure.term, pure_bind]
    change (M).iter (fun p => (M).ret (.inr (0, p.2.2))) ((), (0, Value.unit)) = _
    exact congrFun (Continuous.repeat_bot M (fun p => (0, p.2.2))) _

theorem complete_necessary {fs gs : List (P ⊕ E)} {s t : Bool}
    (h : Complete.Eqv [] (region fs s) (region gs t) [U]) : fs = gs ∧ s = t := by
  have he : EncodesEnv (Γ := []) (κ := Empty) () (fun _ => .unit) := by
    intro i A hi
    simp [At] at hi
  have eq := complete_erasure raw bad bad compatible (region_typed fs s) (region_typed gs t) h _ _ he
  rw [raw_region, raw_region] at eq
  exact trace_inj _ eq

end SSA.NativeEquations.Words.Proofs
