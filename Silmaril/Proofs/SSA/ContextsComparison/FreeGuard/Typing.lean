module

public import Silmaril.SSA.ContextsComparison.FreeGuard.Defs
public import Silmaril.SSA.ContextsComparison.UpTo.Thms
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms

/-! # Both sides satisfy the exact exit contract in the pinned calculus -/

public section

namespace SSA.ContextsComparison.FreeGuard.Proofs

open Nom Ref SepAlg SSA.Std
open scoped ProdAlg

local instance : SepAlg (Tok ℕ (thr ℕ).Fml) :=
  (inferInstance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml)).toSepAlg
local instance : SepAlg (LPart ℕ (Heap ℕ) (thr ℕ).Fml) :=
  (inferInstance : NomSepAlg ℕ (LPart ℕ (Heap ℕ) (thr ℕ).Fml)).toSepAlg

local notation "Der" => CDer (specs ℕ) (eff ℕ) (ax ℕ)

/-- A concrete input with no tokens. -/
theorem inhabited_input : ((heap, emp), Obs.none) ∈ input.sat args := by
  rw [input, ← liftA_star]
  refine ⟨⟨_, _, ?_, ?_, join_comm (InhalePar.join_start (by decide : 1 ≠ 2))⟩, rfl, rfl⟩
  exact (HeapInterference.input_mem (1 : ℕ) (some 0)).1
  exact ⟨.num 5, by rw [address, args, Std.val_var_z]⟩

/-- The ghost assertion determines the split at every entry. -/
theorem precise (γ : (model ℕ).env ctx) : ((footprint.wk (A := .unit)).fam γ).Determinate := by
  change (((HeapInterference.cell ℕ (some 0)).wk (A := .unit)).fam γ.1).Determinate
  rw [HeapInterference.family_eq]
  exact HeapInterference.determinate _ _

/-- The declared precondition and the ghost assertion are separate. -/
theorem independent :
    input.Entails ((liftA (thr ℕ) (footprint.star (((specs ℕ).sp SEOp.free).preAt address .unit))).star .top) := by
  rw [free_preAt, liftA_star]
  exact fun _ _ h => ⟨_, _, h, trivial, join_emp _⟩

private theorem op {r : CTm (thr ℕ) (.unit :: ctx) (.arr .unit) .reg}
    {ε : (eff ℕ).E (.unit :: ctx)}
    (h : Der (.reg .part target.wk r ((liftA (thr ℕ) footprint.wk).star .emp) ε)) :
    Der (.reg .part target (.op SEOp.free address r) input ((eff ℕ).seq ((eff ℕ).act .free address) ε)) := by
  rw [input, star_comm, ← free_preAt address .unit]
  apply CDer.op (𝓔 := eff ℕ) (L := target) (F := liftA (thr ℕ) footprint) (ε := ε)
    .part (f := SEOp.free) address .unit
  rwa [free_postAt, liftA_emp, liftA_wk, star_comm]

/-- Both partial typings admit the same weakened effect. -/
theorem typed :
    Der (.reg .part target havocFirst input Fx.none) ∧ Der (.reg .part target freeFirst input Fx.none) := by
  have cl : CLaw.SubstClosed (eff ℕ) (ax ℕ) := CLaw.substClosed ax_substClosed
  have h : Der (.reg .part target.wk suffix ((liftA (thr ℕ) footprint.wk).star .emp) Fx.one) := by
    rw [star_emp]
    exact SSA.Std.CDer.exit .part .unit (Fx.le_refl _) (fun _ _ h => h)
  have h' := UpTo.typing cl (Q := footprint.wk (A := .unit)) (fun γ => precise γ.1) h
  exact ⟨.subEffectReg .part (UpTo.typing cl precise (op h)) (Fx.le_none _),
    .subEffectReg .part (op h') (Fx.le_none _)⟩

end SSA.ContextsComparison.FreeGuard.Proofs
