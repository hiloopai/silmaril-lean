module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Example.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.SC.Std.Example

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/Example.lean`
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

theorem child1_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => Ref.CRuleD16.NoEqEffectA1) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit, Ty.base SSA.Std.SBase.loc] 0 ∅).star
        (cellF .z 1).wk.assn) Fx.one)
      child1 ((Designated.Ref.obsA (thr 𝔸) [Ty.base SSA.Std.SBase.loc] 0 ∅).star (cellF .z 0).assn) SSA.Std.eff1c9BA) :=
  proof_child1_der μ

theorem prog1_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => Ref.CRuleD16.NoEqEffectA1) (.reg μ
      (.arr (Ty.base SSA.Std.SBase.val) ((Designated.Ref.obsA (thr 𝔸) [Ty.base SSA.Std.SBase.val] ⊤ ∅).star post1) Fx.one)
      prog1 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) SSA.Std.eff19BA) :=
  proof_prog1_der μ

theorem prog1_run :
    (SSA.Std.modelD16 𝔸).M.withSched.Triple (run1 (𝔸 := 𝔸)) {emp}
      (Machine.plus (exitPost ((Designated.Ref.obsA (thr 𝔸) [Ty.base SSA.Std.SBase.val] ⊤ ∅).star post1)
        (Obs.obs ⊤ ∅))) :=
  proof_prog1_run

theorem prog1_total :
    (SSA.Std.modelD16 𝔸).M.withSched.TripleTotal (run1 (𝔸 := 𝔸)) {emp} (Machine.plus (exitPostT post1)) :=
  proof_prog1_total

theorem prog1_returns (g : Heap 𝔸) :
    ¬ (SSA.Std.modelD16 𝔸).M.withSched.Faults (run1 (𝔸 := 𝔸)) g ∧
    ¬ (SSA.Std.modelD16 𝔸).M.withSched.Diverges (run1 (𝔸 := 𝔸)) g ∧
    ¬ (SSA.Std.modelD16 𝔸).M.withSched.Blocked (run1 (𝔸 := 𝔸)) g ∧
    ∀ B (x : Val 𝔸) w', (SSA.Std.modelD16 𝔸).M.withSched.Exits (run1 (𝔸 := 𝔸)) g B x w' → x = Val.num 1 :=
  proof_prog1_returns g

end

end SC.Std

end SSA.Va743ddf4
