module

public import Silmaril.SSA.KrishnaswamiDec16.Std.Example.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Std.Example

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Example.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAxD16 (thrD16 𝔸)}

/-- The child, in each mode: from `obs(0, ∅) ∗ x ↦ 0` it exits with `obs(0, ∅) ∗ x ↦ 1`. -/
theorem child1_derD16 (μ : Mode) :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit, Ty.base SBase.loc] 0 ∅).star
        (cellFD16 .z 1).wk.assn) Fx.one)
      child1D16 ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.loc] 0 ∅).star (cellFD16 .z 0).assn) eff1cD16) :=
  proof_child1_derD16 μ

/-- The program, in each mode: from `obs(⊤, ∅)` it exits at `v` with
`obs(⊤, ∅) ∗ (v = 1 ∧ emp)`. -/
theorem prog1_derD16 (μ : Mode) :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr (Ty.base SBase.val) ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post1D16) Fx.one)
      prog1D16 (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) eff1D16) :=
  proof_prog1_derD16 μ

/-- (T1′) in the partial mode, on the program: every hypothesis of `CDerOn.run_triple_model` holds
of the standard model.  From the empty heap, beside any heap, no run of the scheduler faults, and
at an exit every thread has ended and the main thread has a part in `obs(⊤, _) ∗ (v = 1 ∧ emp)`. -/
theorem prog1_runD16 :
    (modelD16 𝔸).M.withSched.Triple (run1D16 (𝔸 := 𝔸)) {emp}
      (Machine.plus (exitPostD16 ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post1D16)
        (Obs.obs ⊤ ∅))) :=
  proof_prog1_runD16

/-- (T1′) in the total mode, on the program: every hypothesis of `CDerOn.run_tripleTotal_model`
holds of the standard model.  Moreover no run of the scheduler diverges or is blocked. -/
theorem prog1_totalD16 :
    (modelD16 𝔸).M.withSched.TripleTotal (run1D16 (𝔸 := 𝔸)) {emp} (Machine.plus (exitPostTD16 post1D16)) :=
  proof_prog1_totalD16

/-- What `prog1_total` says of the runs.  From any heap `g`, no run of the scheduler on the program
faults, none diverges, none is blocked, and a run that exits returns `1`. -/
theorem prog1_returnsD16 (g : Heap 𝔸) :
    ¬ (modelD16 𝔸).M.withSched.Faults (run1D16 (𝔸 := 𝔸)) g ∧
    ¬ (modelD16 𝔸).M.withSched.Diverges (run1D16 (𝔸 := 𝔸)) g ∧
    ¬ (modelD16 𝔸).M.withSched.Blocked (run1D16 (𝔸 := 𝔸)) g ∧
    ∀ B (x : Val 𝔸) w', (modelD16 𝔸).M.withSched.Exits (run1D16 (𝔸 := 𝔸)) g B x w' → x = Val.num 1 :=
  proof_prog1_returnsD16 g

end

end Std

end SSA
