module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Defs

/-! # A finite flat tree can stop at a tested primitive only -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults

open Silmaril.Isotope LambdaSSA.Semantics

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {l n : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop}
  {faults : Φ → Value α → σ → σ → Prop} {env : Env α} {s t : σ}

private theorem term_probe {a : LambdaSSA.Tm Φ} :
    Tm.Fault instr faults env a s t ↔
      Tm.ExternalDiverges instr (fun f x m => faults f x m t) env a s := by
  constructor
  · intro h
    induction h with
    | op_fault arg call => exact .primitive arg call
    | op_arg _ ih => exact .op_arg ih
    | let₁_arg _ ih => exact .let₁_arg ih
    | let₁_body arg _ ih => exact .let₁_body arg ih
    | pair_left _ ih => exact .pair_left ih
    | pair_right arg _ ih => exact .pair_right arg ih
    | let₂_arg _ ih => exact .let₂_arg ih
    | let₂_body arg _ ih => exact .let₂_body arg ih
    | inl _ ih => exact .inl ih
    | inr _ ih => exact .inr ih
    | case_arg _ ih => exact .case_arg ih
    | case_inl arg _ ih => exact .case_inl arg ih
    | case_inr arg _ ih => exact .case_inr arg ih
    | abort_arg _ ih => exact .abort_arg ih
  · intro h
    induction h with
    | primitive arg call => exact .op_fault arg call
    | op_arg _ ih => exact .op_arg ih
    | let₁_arg _ ih => exact .let₁_arg ih
    | let₁_body arg _ ih => exact .let₁_body arg ih
    | pair_left _ ih => exact .pair_left ih
    | pair_right arg _ ih => exact .pair_right arg ih
    | let₂_arg _ ih => exact .let₂_arg ih
    | let₂_body arg _ ih => exact .let₂_body arg ih
    | inl _ ih => exact .inl ih
    | inr _ ih => exact .inr ih
    | case_arg _ ih => exact .case_arg ih
    | case_inl arg _ ih => exact .case_inl arg ih
    | case_inr arg _ ih => exact .case_inr arg ih
    | abort_arg _ ih => exact .abort_arg ih

theorem flat_probe (r : LambdaSSA.Flat Φ l n) :
    Region.Fault instr faults env r.erase s t ↔
      External.Diverges instr (fun f x m => faults f x m t) (.region env r.erase s) := by
  induction r generalizing env s with
  | br =>
    constructor
    · intro h
      cases h with | br h => exact .fold (.br (term_probe.mp h))
    · intro h
      cases h.unfold with
      | core h => cases h
      | br h => exact .br (term_probe.mpr h)
  | let₁ _ _ ih =>
    constructor
    · intro h
      cases h with
      | let₁_arg h => exact .fold (.let₁_arg (term_probe.mp h))
      | let₁_body arg h => exact .fold_core (.let₁ arg (ih.mp h))
    · intro h
      cases h.unfold with
      | let₁_arg h => exact .let₁_arg (term_probe.mpr h)
      | core h => cases h with | let₁ arg h => exact .let₁_body arg (ih.mpr h)
  | let₂ _ _ ih =>
    constructor
    · intro h
      cases h with
      | let₂_arg h => exact .fold (.let₂_arg (term_probe.mp h))
      | let₂_body arg h => exact .fold_core (.let₂ arg (ih.mp h))
    · intro h
      cases h.unfold with
      | let₂_arg h => exact .let₂_arg (term_probe.mpr h)
      | core h => cases h with | let₂ arg h => exact .let₂_body arg (ih.mpr h)
  | case _ _ _ il ir =>
    constructor
    · intro h
      cases h with
      | case_arg h => exact .fold (.case_arg (term_probe.mp h))
      | case_inl arg h => exact .fold_core (.case_inl arg (il.mp h))
      | case_inr arg h => exact .fold_core (.case_inr arg (ir.mp h))
    · intro h
      cases h.unfold with
      | case_arg h => exact .case_arg (term_probe.mpr h)
      | core h =>
        cases h with
        | case_inl arg h => exact .case_inl arg (il.mpr h)
        | case_inr arg h => exact .case_inr arg (ir.mpr h)

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults
