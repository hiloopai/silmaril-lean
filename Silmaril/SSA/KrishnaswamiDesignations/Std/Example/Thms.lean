module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.Example.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Std.Example

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Example.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx (thr 𝔸)}

/-- The child, in each mode: from `obs(0, ∅) ∗ x ↦ 0` it exits with `obs(0, ∅) ∗ x ↦ 1`. -/
theorem child1_der (μ : Mode) :
    CDerOn (specs 𝔸) (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr .unit ((Ref.obsA (thr 𝔸) [.unit, Ty.base SBase.loc] 0 ∅).star
        (cellF .z 1).wk.assn) Fx.one)
      child1 ((Ref.obsA (thr 𝔸) [Ty.base SBase.loc] 0 ∅).star (cellF .z 0).assn) eff1c9BA) :=
  proof_child1_der μ

/-- The program, in each mode: from `obs(⊤, ∅)` it exits at `v` with
`obs(⊤, ∅) ∗ (v = 1 ∧ emp)`. -/
theorem prog1_der (μ : Mode) :
    CDerOn (specs 𝔸) (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr (Ty.base SBase.val) ((Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post1) Fx.one)
      prog1 (Ref.obsA (thr 𝔸) [] ⊤ ∅) eff19BA) :=
  proof_prog1_der μ

/-- (T1′) in the partial mode, on the program: every hypothesis of `CDerOn.run_triple_model` holds
of the standard model.  From the empty heap, beside any heap, no run of the scheduler faults, and
at an exit every thread has ended and the main thread has a part in `obs(⊤, _) ∗ (v = 1 ∧ emp)`. -/
theorem prog1_run :
    (model 𝔸).M.withSched.Triple (run1 (𝔸 := 𝔸)) {emp}
      (Machine.plus (exitPost ((Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post1)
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

end SSA.Designated
