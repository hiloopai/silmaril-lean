module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Operational
public import Silmaril.SSA.IndexedLambdaSSA.Institution.Signatures
public import Mathlib.CategoryTheory.Category.Preorder

/-! # Operational models of typed instruction signatures -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Nested

open Silmaril.Isotope CategoryTheory
open Isotope.Institution (InstrSig)
open LambdaSSA.Semantics (Env)

universe v w
variable {α A : Type v} {σ : Type w}

instance : PartialOrder (Outcomes σ A) :=
  PartialOrder.lift (fun a => (a.returns, a.faults, a.diverges))
    (fun _ _ h => Outcomes.ext (congrArg Prod.fst h)
      (congrArg (fun x => x.2.1) h) (congrArg (fun x => x.2.2) h))

namespace Typed

variable {τ ε : Type} {P Q : InstrSig τ ε}

/-- Erased, stateful may-interpretations on fixed carriers. An arrow is
inclusion of successes, faults and divergent inputs, pointwise. No
progress, preservation of runtime types or purity condition is imposed. -/
structure Model (α : Type v) (σ : Type w) (P : InstrSig τ ε) where
  call : P.Instr → Value α → Outcomes σ (Value α)

instance : PartialOrder (Model α σ P) :=
  PartialOrder.lift Model.call (fun ⟨_⟩ ⟨_⟩ h => congrArg Model.mk h)

def reduct (g : P ⟶ Q) (N : Model α σ Q) : Model α σ P := ⟨N.call ∘ g.instr⟩

def reductFunctor (α : Type v) (σ : Type w) (g : P ⟶ Q) : Model α σ Q ⥤ Model α σ P :=
  (show Monotone (reduct (α := α) (σ := σ) g) from fun _ _ h f => h (g.instr f)).functor

def machine (M : Model α σ P) : Operations P.Instr α (Outcomes σ) :=
  runs (fun f x => (M.call f x).returns) (fun f x => (M.call f x).faults) (fun f x => (M.call f x).diverges)

def binaryRun (M : Model α σ P) (env : Env α) (a : LambdaSSA.Region P.Instr) : Outcomes σ (Jump α) :=
  native (fun f x => (M.call f x).returns) (fun f x => (M.call f x).faults) (fun f x => (M.call f x).diverges) env a

theorem machine_eq {p : Profile} (M : Model α σ P) (env : Env α) (a : Region p P.Instr) :
    (machine M).region env a = binaryRun M env a.expand :=
  region_eq _ _ _ env a

end Typed
end Silmaril.SSA.IndexedLambdaSSA.Nested
