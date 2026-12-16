module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Defs

public section

namespace Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.Relational

open _root_.SSA.Indexed.MLIR.Regions.Relational
open Silmaril.MLIR.Institution (Model Assignment Block)
open Silmaril.MLIRSSA (sig packet instr encode block)
open Silmaril.Calculi.SSABridge.Relational (pack step environment eval_iff pack_injective)

variable {S : Silmaril.MLIR.Institution.Signature false} (M : Model S)
    {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}

theorem pack_fields (Γ : Fin n → S.Ty) (x : Assignment M.carrier Γ) :
    pack (interp M) (packet Γ) (fields M.carrier Γ x) = encode M x := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n _ ih =>
    exact congrArg (Silmaril.Isotope.Value.pair (.atom ⟨Γ 0, x 0⟩)) (ih (Fin.tail Γ) (Fin.tail x))

private theorem pop_fields (o : Silmaril.MLIRSSA.Symbol S) (x : Assignment M.carrier o.profile.operand) :
    (interp M).pop o (fields M.carrier o.profile.operand x) =
      fields M.carrier o.profile.result (M.op o.op x (fun r => Fin.elim0 r)) :=
  congrArg (fun a => fields M.carrier o.profile.result (M.op o.op a (fun r => Fin.elim0 r)))
    ((fields M.carrier o.profile.operand).symm_apply_apply x)

theorem step_eq : step (interp M) = instr M := by
  funext o v s w t
  cases o with
  | imp f => exact Empty.elim f
  | pure o =>
    apply propext
    constructor
    · rintro ⟨z, hv, hw⟩
      obtain ⟨x, rfl⟩ := (fields M.carrier o.profile.operand).surjective z
      refine ⟨x, hv.symm.trans (pack_fields M _ x), hw.symm.trans ?_⟩
      exact (congrArg _ (pop_fields M o x)).trans (pack_fields M _ _)
    · rintro ⟨x, rfl, rfl⟩
      refine ⟨fields M.carrier o.profile.operand x, pack_fields M _ x, ?_⟩
      exact (congrArg _ (pop_fields M o x)).trans (pack_fields M _ _)

private theorem env_eq (x : Assignment M.carrier Γ) :
    environment (interp M) [packet Γ] (input M Γ x) = (fun _ => encode M x) := by
  funext i
  rw [Fin.eq_zero i]
  exact pack_fields M Γ x

theorem block_value (u : Block S Γ Δ) (x : Assignment M.carrier Γ) :
    (interp M).interpP (block u) (input M Γ x) =
      fields M.carrier Δ (fun i => (u i).denote M x) := by
  apply pack_injective (interp M) (packet Δ)
  rw [pack_fields]
  apply (Silmaril.MLIRSSA.block_eval_iff M u x _).mp
  unfold Silmaril.MLIRSSA.Returns
  rw [← step_eq, ← env_eq]
  apply (eval_iff (interp M) (block u) (input M Γ x) _).mpr
  rw [(interp M).interp_pure]
  exact ⟨_, rfl, rfl⟩

theorem branch_value (u : Block S Γ Δ) (x : Assignment M.carrier Γ) :
    (interp M).interpL (branch u).tr (input M Γ x) =
      ({Sum.inr (fields M.carrier Δ (fun i => (u i).denote M x))} :
        Set (PEmpty ⊕ (packet Δ).interp M.carrier)) :=
  congrArg (fun y => ({Sum.inr y} : Set (PEmpty ⊕ (packet Δ).interp M.carrier))) (block_value M u x)

theorem branch_agree (u v : Block S Γ Δ) :
    (interp M).interpL (branch u).tr = (interp M).interpL (branch v).tr ↔
      ∀ x i, (u i).denote M x = (v i).denote M x := by
  constructor
  · intro h x
    have hy := (branch_value M u x).symm.trans ((congrFun h (input M Γ x)).trans (branch_value M v x))
    exact congrFun ((fields M.carrier Δ).injective (Sum.inr.inj (Set.singleton_injective hy)))
  · intro h
    funext d
    obtain ⟨x, rfl⟩ := (input M Γ).surjective d
    rw [branch_value, branch_value, funext (h x)]

end Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.Relational
