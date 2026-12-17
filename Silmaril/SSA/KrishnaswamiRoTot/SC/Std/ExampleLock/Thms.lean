module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.ExampleLock.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.OpLift.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.Closed.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.SC.Std.ExampleLock

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/ExampleLock.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (SBase)
open Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Designated.Ref.CAx (thr 𝔸)}

theorem child2_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRule.NoEqEffectA1) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit, Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfF.wk.assn) Fx.one)
      child2 ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfF.assn) SSA.Std.eff2c9BA) :=
  proof_child2_der μ

theorem rest2W_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRule.NoEqEffectA1) (.reg μ
      (LTyR.wk (LTyR.wk (LTyR.wk (LTyR.wk (.arr (Ty.base SBase.val)
        ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2) Fx.one)))))
      rest2W
      ((liftA (thr 𝔸) (pt (.var (.s (.s (.s .z)))) (.var .z))).star
        (((Designated.Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
          (heldA (1 / 2) SSA.Std.half_pos' SSA.Std.half_le_one (.var (.s (.s .z))) lockR.wk.wk.wk)).star
          (handle (.var (.s .z)) halfF.wk.wk)))
      (Fx.both Fx.one (Fx.both Fx.nbOnly (Fx.both Fx.none
        (Fx.both Fx.nbOnly (Fx.both Fx.detNb Fx.one)))))) :=
  proof_rest2W_der μ

theorem prog2_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRule.NoEqEffectA1) (.reg μ
      (.arr (Ty.base SBase.val) ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2) Fx.one)
      prog2 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) SSA.Std.eff29BA) :=
  proof_prog2_der μ

theorem prog2_run :
    (model 𝔸).M.withSched.Triple (run2 (𝔸 := 𝔸)) {emp}
      (Machine.plus (exitPost ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2)
        (Obs.obs ⊤ ∅))) :=
  proof_prog2_run

theorem prog2_total :
    (model 𝔸).M.withSched.TripleTotal (run2 (𝔸 := 𝔸)) {emp} (Machine.plus (exitPostT post2)) :=
  proof_prog2_total

theorem prog2_runs (g : Heap 𝔸) :
    ¬ (model 𝔸).M.withSched.Faults (run2 (𝔸 := 𝔸)) g ∧
    ¬ (model 𝔸).M.withSched.Diverges (run2 (𝔸 := 𝔸)) g ∧
    ¬ (model 𝔸).M.withSched.Blocked (run2 (𝔸 := 𝔸)) g :=
  proof_prog2_runs g

end

end SSA.V029ee33c.SC.Std
