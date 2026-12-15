module

public import Silmaril.Calculi.MLIRSSA.Defs
import Silmaril.Proofs.Calculi.MLIRSSA.Execution

public section

namespace Silmaril.MLIRSSA

open MLIR.Institution
open Isotope (Value)
open Calculi.SSABridge (context typeCode toRegion_typed)

variable {S : MLIR.Institution.Signature false} {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}

/-- Injectivity is at a fixed profile, including the empty profile. -/
theorem encode_injective (M : Model S) : Function.Injective (encode (Γ := Γ) M) :=
  Proofs.MLIRSSA.encode_injective M

theorem deterministic (M : Model S) : Isotope.LetIter.Semantics.InstrDeterministic (instr M) :=
  Proofs.MLIRSSA.deterministic M

theorem region_typed (b : Block S Γ Δ) :
    (region b).HasType (context (S := sig S) [packet Γ]).toList [typeCode (packet Δ)] :=
  toRegion_typed (block b)

/-- Every input has exactly the packed MLIR answer under native LetIter execution. -/
theorem block_eval_iff (M : Model S) (b : Block S Γ Δ) (env : Assignment M.carrier Γ)
    (v : Value (Atom M)) :
    Returns (instr M) (fun _ => encode M env) (block b) v ↔
      v = encode M (fun i => (b i).denote M env) :=
  Proofs.MLIRSSA.block_eval_iff M b env v

/-- Native λSSA exits exactly at label zero with the packed answer. -/
theorem region_eval_iff (M : Model S) (b : Block S Γ Δ) (env : Assignment M.carrier Γ)
    (l : Nat) (v : Value (Atom M)) :
    exits M Γ (region b) env l v ↔ l = 0 ∧ v = encode M (fun i => (b i).denote M env) :=
  Proofs.MLIRSSA.region_eval_iff M b env l v

theorem region_agree (M : Model S) (a b : Block S Γ Δ) :
    exits M Γ (region a) = exits M Γ (region b) ↔
      ∀ env i, (a i).denote M env = (b i).denote M env :=
  Proofs.MLIRSSA.region_agree M a b

/-- The free model separates even the raw compiled codes at a fixed judgment. -/
theorem region_injective : Function.Injective (region (S := S) (Γ := Γ) (Δ := Δ)) :=
  Proofs.MLIRSSA.region_injective

theorem block_injective : Function.Injective (block (S := S) (Γ := Γ) (Δ := Δ)) :=
  fun _ _ h => region_injective (congrArg Calculi.SSABridge.toRegion h)

/-- Validate two MLIR rewrites by comparing independently supplied λSSA candidates. -/
theorem validate (M : Model S) (e : Equation S)
    (r t : Isotope.LambdaSSA.Region (Calculi.SSABridge.Op (sig S)))
    (hr : exits M e.context r = exits M e.context (region e.lhs))
    (ht : exits M e.context t = exits M e.context (region e.rhs)) :
    e.Holds M ↔ exits M e.context r = exits M e.context t := by
  rw [hr, ht, region_agree]
  rfl

end Silmaril.MLIRSSA
