module

public import Silmaril.SSA.Krishnaswami9BA.Std.ExampleLock.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Std.ExampleLock

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/ExampleLock.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx9BA (thrD16 𝔸)}

/-- The child, in each mode: from `obs(1, ∅) ∗ lock_½(ℓ, x ↦ −)` it exits with the same. -/
theorem child2_der9BA (μ : Mode) :
    CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit, Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfFD16.wk.assn) Fx.one)
      child29BA ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfFD16.assn) eff2c9BA) :=
  proof_child2_der9BA μ

/-- The main thread after its `acquire` and the rule `∃`, over the value `v'` of the cell. -/
theorem rest2W_der9BA (μ : Mode) :
    CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (LTyRD16.wk (LTyRD16.wk (LTyRD16.wk (LTyRD16.wk (.arr (Ty.base SBase.val)
        ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2D16) Fx.one)))))
      rest2W9BA
      ((liftAD16 (thrD16 𝔸) (ptD16 (.var (.s (.s (.s .z)))) (.var .z))).star
        (((Ref.obsAD16 (thrD16 𝔸) _ ⊤ (insert 0 ∅)).star
          (heldAD16 (1 / 2) half_pos' half_le_one (.var (.s (.s .z))) lockRD16.wk.wk.wk)).star
          (handleD16 (.var (.s .z)) halfFD16.wk.wk)))
      (Fx.both Fx.one (Fx.both Fx.nbOnly (Fx.both Fx.none
        (Fx.both Fx.nbOnly (Fx.both Fx.detNb Fx.one)))))) :=
  proof_rest2W_der9BA μ

/-- The program, in each mode: from `obs(⊤, ∅)` it exits with `obs(⊤, ∅) ∗ emp`. -/
theorem prog2_der9BA (μ : Mode) :
    CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr (Ty.base SBase.val) ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2D16) Fx.one)
      prog29BA (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) eff29BA) :=
  proof_prog2_der9BA μ

/-- (T1′) in the partial mode, on the program: every hypothesis of `CDerOn.run_triple_model` holds
of the standard model.  From the empty heap, beside any heap, no run of the scheduler faults, and
at an exit every thread has ended and the main thread has the part `emp`. -/
theorem prog2_run9BA :
    (modelD16 𝔸).M.withSched.Triple (run29BA (𝔸 := 𝔸)) {emp}
      (Machine.plus (exitPostD16 ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2D16)
        (Obs.obs ⊤ ∅))) :=
  proof_prog2_run9BA

/-- (T1′) in the total mode, on the program: every hypothesis of `CDerOn.run_tripleTotal_model`
holds of the standard model.  Moreover no run of the scheduler diverges or is blocked. -/
theorem prog2_total9BA :
    (modelD16 𝔸).M.withSched.TripleTotal (run29BA (𝔸 := 𝔸)) {emp} (Machine.plus (exitPostTD16 post2D16)) :=
  proof_prog2_total9BA

/-- What `prog2_total` says of the runs.  From any heap `g`, no run of the scheduler on the program
faults, none diverges, and none is blocked. -/
theorem prog2_runs9BA (g : Heap 𝔸) :
    ¬ (modelD16 𝔸).M.withSched.Faults (run29BA (𝔸 := 𝔸)) g ∧
    ¬ (modelD16 𝔸).M.withSched.Diverges (run29BA (𝔸 := 𝔸)) g ∧
    ¬ (modelD16 𝔸).M.withSched.Blocked (run29BA (𝔸 := 𝔸)) g := by
  have hj : Join (emp : Heap 𝔸) g g := join_comm (join_emp g)
  obtain ⟨hT, hD⟩ := prog2_total9BA (𝔸 := 𝔸)
  exact ⟨(hT emp rfl g g hj).1, (hD emp rfl g g hj).1, (hD emp rfl g g hj).2⟩

end

end Std

end SSA
