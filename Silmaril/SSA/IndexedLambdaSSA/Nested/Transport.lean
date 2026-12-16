module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Models
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Models

/-! # Operational transport along signature maps and model arrows -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA.Nested.Typed

open Silmaril.Isotope CategoryTheory
open Isotope.Institution (InstrSig)
open LambdaSSA.Semantics (Env)

universe v w
variable {τ ε : Type} {P Q : InstrSig τ ε} {α : Type v} {σ : Type w} {p : Profile}

theorem binary_reduct (g : P ⟶ Q) (N : Model α σ Q) (env : Env α) (a : LambdaSSA.Region P.Instr) :
    binaryRun N env (a.mapInstr g.instr) = binaryRun (reduct g N) env a :=
  Proofs.SSA.IndexedLambdaSSA.Nested.binary_reduct g N env a

/-- Follows actual opcode relabelling on the written syntax, even
when the signature map identifies primitives. -/
theorem region_reduct (g : P ⟶ Q) (N : Model α σ Q) (env : Env α) (a : Region p P.Instr) :
    (machine N).region env (a.mapInstr g.instr) = (machine (reduct g N)).region env a := by
  rw [machine_eq, Region.expand_mapInstr, machine_eq, binary_reduct]

theorem binary_mono {M N : Model α σ P} (h : M ⟶ N) (env : Env α) (a : LambdaSSA.Region P.Instr) :
    binaryRun M env a ≤ binaryRun N env a :=
  Proofs.SSA.IndexedLambdaSSA.Nested.binary_mono (leOfHom h) env a

/-- Each of the three may-outcomes survives an inclusion. Absence of
replies is not monotone under this extension. -/
theorem region_mono {M N : Model α σ P} (h : M ⟶ N) (env : Env α) (a : Region p P.Instr) :
    (machine M).region env a ≤ (machine N).region env a := by
  rw [machine_eq, machine_eq]
  exact binary_mono h env a.expand

end Silmaril.SSA.IndexedLambdaSSA.Nested.Typed
