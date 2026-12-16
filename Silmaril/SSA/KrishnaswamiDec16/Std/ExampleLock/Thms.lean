module

public import Silmaril.SSA.KrishnaswamiDec16.Std.ExampleLock.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Std.ExampleLock

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/ExampleLock.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAxD16 (thrD16 𝔸)}

/-- The child, in each mode: from `obs(1, ∅) ∗ lock_½(ℓ, x ↦ −)` it exits with the same. -/
theorem child2_derD16 (μ : Mode) :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit, Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfFD16.wk.assn) Fx.one)
      child2D16 ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfFD16.assn) eff2cD16) :=
  proof_child2_derD16 μ

/-- The main thread after its `acquire` and the rule `∃`, over the value `v'` of the cell. -/
theorem rest2W_derD16 (μ : Mode) :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (LTyRD16.wk (LTyRD16.wk (LTyRD16.wk (LTyRD16.wk (.arr (Ty.base SBase.val)
        ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2D16) Fx.one)))))
      rest2WD16
      ((liftAD16 (thrD16 𝔸) (ptD16 (.var (.s (.s (.s .z)))) (.var .z))).star
        (((Ref.obsAD16 (thrD16 𝔸) _ ⊤ (insert 0 ∅)).star
          (heldAD16 (1 / 2) half_pos' half_le_one (.var (.s (.s .z))) lockRD16.wk.wk.wk)).star
          (handleD16 (.var (.s .z)) halfFD16.wk.wk)))
      (SFx.both SFx.one (SFx.both SFx.nbOnly (SFx.both SFx.none
        (SFx.both SFx.nbOnly (SFx.both SFx.detNb SFx.one)))))) :=
  proof_rest2W_derD16 μ

/-- The program, in each mode: from `obs(⊤, ∅)` it exits with `obs(⊤, ∅) ∗ emp`. -/
theorem prog2_derD16 (μ : Mode) :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr (Ty.base SBase.val) ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2D16) Fx.one)
      prog2D16 (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) eff2D16) :=
  proof_prog2_derD16 μ

/-- (T1′) in the partial mode, on the program: every hypothesis of `CDerOn.run_triple_model` holds
of the standard model.  From the empty heap, beside any heap, no run of the scheduler faults, and
at an exit every thread has ended and the main thread has the part `emp`. -/
theorem prog2_runD16 :
    (modelD16 𝔸).M.withSched.Triple (run2D16 (𝔸 := 𝔸)) {emp}
      (Machine.plus (exitPostD16 ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2D16)
        (Obs.obs ⊤ ∅))) :=
  proof_prog2_runD16

/-- (T1′) in the total mode, on the program: every hypothesis of `CDerOn.run_tripleTotal_model`
holds of the standard model.  Moreover no run of the scheduler diverges or is blocked. -/
theorem prog2_totalD16 :
    (modelD16 𝔸).M.withSched.TripleTotal (run2D16 (𝔸 := 𝔸)) {emp} (Machine.plus (exitPostTD16 post2D16)) :=
  proof_prog2_totalD16

/-- What `prog2_total` says of the runs.  From any heap `g`, no run of the scheduler on the program
faults, none diverges, and none is blocked. -/
theorem prog2_runsD16 (g : Heap 𝔸) :
    ¬ (modelD16 𝔸).M.withSched.Faults (run2D16 (𝔸 := 𝔸)) g ∧
    ¬ (modelD16 𝔸).M.withSched.Diverges (run2D16 (𝔸 := 𝔸)) g ∧
    ¬ (modelD16 𝔸).M.withSched.Blocked (run2D16 (𝔸 := 𝔸)) g := by
  have hj : Join (emp : Heap 𝔸) g g := join_comm (join_emp g)
  obtain ⟨hT, hD⟩ := prog2_totalD16 (𝔸 := 𝔸)
  exact ⟨(hT emp rfl g g hj).1, (hD emp rfl g g hj).1, (hD emp rfl g g hj).2⟩

end

end Std

end SSA
