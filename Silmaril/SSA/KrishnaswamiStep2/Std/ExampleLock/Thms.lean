module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.ExampleLock.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.OpLift.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Std.ExampleLock

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/ExampleLock.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref
open _root_.SSA.Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Designated.Ref.CAx (thr 𝔸)}

local macro "ok" : term => `(by decide)

/-- The child, in each mode: from `obs(1, ∅) ∗ lock_½(ℓ, x ↦ −)` it exits with the same. -/
theorem child2_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Ref.CRule.NoEqEffectA1) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit, Ty.base SSA.Std.SBase.lck, Ty.base SSA.Std.SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfF.wk.assn) Fx.one)
      child2 ((Designated.Ref.obsA (thr 𝔸) [Ty.base SSA.Std.SBase.lck, Ty.base SSA.Std.SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfF.assn) SSA.Std.eff2c9BA) :=
  proof_child2_der μ

/-- The main thread after its `acquire` and the rule `∃`, over the value `v'` of the cell. -/
theorem rest2W_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Ref.CRule.NoEqEffectA1) (.reg μ
      (LTyR.wk (LTyR.wk (LTyR.wk (LTyR.wk (.arr (Ty.base SSA.Std.SBase.val)
        ((Designated.Ref.obsA (thr 𝔸) [Ty.base SSA.Std.SBase.val] ⊤ ∅).star post2) Fx.one)))))
      rest2W
      ((liftA (thr 𝔸) (pt (.var (.s (.s (.s .z)))) (.var .z))).star
        (((Designated.Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
          (heldA (1 / 2) SSA.Std.half_pos' SSA.Std.half_le_one (.var (.s (.s .z))) lockR.wk.wk.wk)).star
          (handle (.var (.s .z)) halfF.wk.wk)))
      (Fx.both Fx.one (Fx.both Fx.nbOnly (Fx.both Fx.none
        (Fx.both Fx.nbOnly (Fx.both Fx.detNb Fx.one)))))) :=
  proof_rest2W_der μ

/-- The program, in each mode: from `obs(⊤, ∅)` it exits with `obs(⊤, ∅) ∗ emp`. -/
theorem prog2_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Ref.CRule.NoEqEffectA1) (.reg μ
      (.arr (Ty.base SSA.Std.SBase.val) ((Designated.Ref.obsA (thr 𝔸) [Ty.base SSA.Std.SBase.val] ⊤ ∅).star post2) Fx.one)
      prog2 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) SSA.Std.eff29BA) :=
  proof_prog2_der μ

/-- (T1′) in the partial mode, on the program: every hypothesis of `CDerOn.run_triple_model` holds
of the standard model.  From the empty heap, beside any heap, no run of the scheduler faults, and
at an exit every thread has ended and the main thread has the part `emp`. -/
theorem prog2_run :
    (model 𝔸).M.withSched.Triple (run2 (𝔸 := 𝔸)) {emp}
      (Machine.plus (exitPost ((Designated.Ref.obsA (thr 𝔸) [Ty.base SSA.Std.SBase.val] ⊤ ∅).star post2)
        (Obs.obs ⊤ ∅))) :=
  proof_prog2_run

/-- (T1′) in the total mode, on the program: every hypothesis of `CDerOn.run_tripleTotal_model`
holds of the standard model.  Moreover no run of the scheduler diverges or is blocked. -/
theorem prog2_total :
    (model 𝔸).M.withSched.TripleTotal (run2 (𝔸 := 𝔸)) {emp} (Machine.plus (exitPostT post2)) :=
  proof_prog2_total

/-- What `prog2_total` says of the runs.  From any heap `g`, no run of the scheduler on the program
faults, none diverges, and none is blocked. -/
theorem prog2_runs (g : Heap 𝔸) :
    ¬ (model 𝔸).M.withSched.Faults (run2 (𝔸 := 𝔸)) g ∧
    ¬ (model 𝔸).M.withSched.Diverges (run2 (𝔸 := 𝔸)) g ∧
    ¬ (model 𝔸).M.withSched.Blocked (run2 (𝔸 := 𝔸)) g := by
  have hj : Join (emp : Heap 𝔸) g g := join_comm (join_emp g)
  obtain ⟨hT, hD⟩ := prog2_total (𝔸 := 𝔸)
  exact ⟨(hT emp rfl g g hj).1, (hD emp rfl g g hj).1, (hD emp rfl g g hj).2⟩

end

end SC.Std

end SSA.Vff77e904
