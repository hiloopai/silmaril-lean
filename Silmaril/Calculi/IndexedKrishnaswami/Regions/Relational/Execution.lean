module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Defs
import Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.Relational.Execution

/-! # The native SSA instructions and the relational interpretation coincide -/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions.Relational

open Silmaril.MLIR.Institution (Model Assignment)
open Silmaril.MLIRSSA (sig packet instr encode block)
open Silmaril.Calculi.SSABridge.Relational (pack step)

variable {S : Silmaril.MLIR.Institution.Signature false} (M : Model S)
    {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}

theorem pack_fields (Γ : Fin n → S.Ty) (x : Assignment M.carrier Γ) :
    pack (interp M) (packet Γ) (fields M.carrier Γ x) = encode M x :=
  Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.Relational.pack_fields M Γ x

/-- Equality of instruction relations on all native values, even malformed inputs. -/
theorem step_eq : step (interp M) = instr M :=
  Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.Relational.step_eq M

theorem block_value (u : Silmaril.MLIR.Institution.Block S Γ Δ) (x : Assignment M.carrier Γ) :
    (interp M).interpP (block u) (input M Γ x) =
      fields M.carrier Δ (fun i => (u i).denote M x) :=
  Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.Relational.block_value M u x

/-- The singleton label context erases to a sum with an empty left summand.
Its only exit lives on the right, even for an empty output packet. -/
theorem branch_value (u : Silmaril.MLIR.Institution.Block S Γ Δ) (x : Assignment M.carrier Γ) :
    (interp M).interpL (branch u).tr (input M Γ x) =
      ({Sum.inr (fields M.carrier Δ (fun i => (u i).denote M x))} :
        Set (PEmpty ⊕ (packet Δ).interp M.carrier)) :=
  Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.Relational.branch_value M u x

theorem branch_agree (u v : Silmaril.MLIR.Institution.Block S Γ Δ) :
    (interp M).interpL (branch u).tr = (interp M).interpL (branch v).tr ↔
      ∀ x i, (u i).denote M x = (v i).denote M x :=
  Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.Relational.branch_agree M u v

/-- No two distinct pure first-order blocks collapse under the *provable*
lexical equations. This already applies before restricting the models. -/
theorem branch_eqv (u v : Silmaril.MLIR.Institution.Block S Γ Δ) :
    Rgn.Eqv (branch u) (branch v) ↔ u = v :=
  ⟨fun h => (Silmaril.MLIRSSA.valid_iff ⟨_, _, Γ, Δ, u, v⟩).mp
    (fun N => (branch_agree N u v).mp ((interp N).sound_lab h)), fun h => Rgn.Eqv.of_eq (congrArg branch h)⟩

end SSA.Indexed.MLIR.Regions.Relational
