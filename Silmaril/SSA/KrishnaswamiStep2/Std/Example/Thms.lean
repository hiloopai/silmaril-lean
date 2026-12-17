module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.Example.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.OpLift.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Std.Example

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Example.lean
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

/-- The child, in each mode: from `obs(0, ∅) ∗ x ↦ 0` it exits with `obs(0, ∅) ∗ x ↦ 1`. -/
theorem child1_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Ref.CRule.NoEqEffectA1) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit, Ty.base SSA.Std.SBase.loc] 0 ∅).star
        (cellF .z 1).wk.assn) Fx.one)
      child1 ((Designated.Ref.obsA (thr 𝔸) [Ty.base SSA.Std.SBase.loc] 0 ∅).star (cellF .z 0).assn) SSA.Std.eff1c9BA) :=
  proof_child1_der μ

/-- The program, in each mode: from `obs(⊤, ∅)` it exits at `v` with
`obs(⊤, ∅) ∗ (v = 1 ∧ emp)`. -/
theorem prog1_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Ref.CRule.NoEqEffectA1) (.reg μ
      (.arr (Ty.base SSA.Std.SBase.val) ((Designated.Ref.obsA (thr 𝔸) [Ty.base SSA.Std.SBase.val] ⊤ ∅).star post1) Fx.one)
      prog1 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) SSA.Std.eff19BA) :=
  proof_prog1_der μ

/-- (T1′) in the partial mode, on the program: every hypothesis of `CDerOn.run_triple_model` holds
of the standard model.  From the empty heap, beside any heap, no run of the scheduler faults, and
at an exit every thread has ended and the main thread has a part in `obs(⊤, _) ∗ (v = 1 ∧ emp)`. -/
theorem prog1_run :
    (model 𝔸).M.withSched.Triple (run1 (𝔸 := 𝔸)) {emp}
      (Machine.plus (exitPost ((Designated.Ref.obsA (thr 𝔸) [Ty.base SSA.Std.SBase.val] ⊤ ∅).star post1)
        (Obs.obs ⊤ ∅))) :=
  proof_prog1_run

/-- (T1′) in the total mode, on the program: every hypothesis of `CDerOn.run_tripleTotal_model`
holds of the standard model.  Moreover no run of the scheduler diverges or is blocked. -/
theorem prog1_total :
    (model 𝔸).M.withSched.TripleTotal (run1 (𝔸 := 𝔸)) {emp} (Machine.plus (exitPostT post1)) :=
  proof_prog1_total

/-- What `prog1_total` says of the runs.  From any heap `g`, no run of the scheduler on the program
faults, none diverges, none is blocked, and a run that exits returns `1`. -/
theorem prog1_returns (g : Heap 𝔸) :
    ¬ (model 𝔸).M.withSched.Faults (run1 (𝔸 := 𝔸)) g ∧
    ¬ (model 𝔸).M.withSched.Diverges (run1 (𝔸 := 𝔸)) g ∧
    ¬ (model 𝔸).M.withSched.Blocked (run1 (𝔸 := 𝔸)) g ∧
    ∀ B (x : Val 𝔸) w', (model 𝔸).M.withSched.Exits (run1 (𝔸 := 𝔸)) g B x w' → x = Val.num 1 :=
  proof_prog1_returns g

end

end SC.Std

end SSA.Vff77e904
