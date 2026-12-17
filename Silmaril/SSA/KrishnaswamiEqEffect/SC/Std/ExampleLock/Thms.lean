module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.ExampleLock.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.SC.Std.ExampleLock

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/ExampleLock.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Vff77e904.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Designated.Ref.CAx (thr 𝔸)}

local macro "ok" : term => `(by decide)

theorem child2_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => Ref.CRuleD16.NoEqEffectA1) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit, Ty.base SSA.Std.SBase.lck, Ty.base SSA.Std.SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfF.wk.assn) Fx.one)
      child2 ((Designated.Ref.obsA (thr 𝔸) [Ty.base SSA.Std.SBase.lck, Ty.base SSA.Std.SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfF.assn) SSA.Std.eff2c9BA) :=
  proof_child2_der μ

theorem rest2W_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => Ref.CRuleD16.NoEqEffectA1) (.reg μ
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

theorem prog2_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => Ref.CRuleD16.NoEqEffectA1) (.reg μ
      (.arr (Ty.base SSA.Std.SBase.val) ((Designated.Ref.obsA (thr 𝔸) [Ty.base SSA.Std.SBase.val] ⊤ ∅).star post2) Fx.one)
      prog2 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) SSA.Std.eff29BA) :=
  proof_prog2_der μ

theorem prog2_run :
    (SSA.Std.modelD16 𝔸).M.withSched.Triple (run2 (𝔸 := 𝔸)) {emp}
      (Machine.plus (exitPost ((Designated.Ref.obsA (thr 𝔸) [Ty.base SSA.Std.SBase.val] ⊤ ∅).star post2)
        (Obs.obs ⊤ ∅))) :=
  proof_prog2_run

theorem prog2_total :
    (SSA.Std.modelD16 𝔸).M.withSched.TripleTotal (run2 (𝔸 := 𝔸)) {emp} (Machine.plus (exitPostT post2)) :=
  proof_prog2_total

theorem prog2_runs (g : Heap 𝔸) :
    ¬ (SSA.Std.modelD16 𝔸).M.withSched.Faults (run2 (𝔸 := 𝔸)) g ∧
    ¬ (SSA.Std.modelD16 𝔸).M.withSched.Diverges (run2 (𝔸 := 𝔸)) g ∧
    ¬ (SSA.Std.modelD16 𝔸).M.withSched.Blocked (run2 (𝔸 := 𝔸)) g := by
  have hj : Join (emp : Heap 𝔸) g g := join_comm (join_emp g)
  obtain ⟨hT, hD⟩ := prog2_total (𝔸 := 𝔸)
  exact ⟨(hT emp rfl g g hj).1, (hD emp rfl g g hj).1, (hD emp rfl g g hj).2⟩

end

end SC.Std

end SSA.Va743ddf4
