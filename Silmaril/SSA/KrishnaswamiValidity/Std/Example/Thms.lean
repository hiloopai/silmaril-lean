module

public import Silmaril.SSA.Krishnaswami9BA.Std.Example.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.Eff.Thms
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Std.Example

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Example.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx9BA (thrD16 𝔸)}

/-- The child, in each mode: from `obs(0, ∅) ∗ x ↦ 0` it exits with `obs(0, ∅) ∗ x ↦ 1`. -/
theorem Graded.child1_der (μ : Mode) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit, Ty.base SBase.loc] 0 ∅).star
        (cellFD16 .z 1).wk.assn) Fx.one)
      child19BA ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.loc] 0 ∅).star (cellFD16 .z 0).assn) eff1c9BA) :=
  Graded.proof_child1_der μ

/-- The program, in each mode: from `obs(⊤, ∅)` it exits at `v` with
`obs(⊤, ∅) ∗ (v = 1 ∧ emp)`. -/
theorem Graded.prog1_der (μ : Mode) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr (Ty.base SBase.val) ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post1D16) Fx.one)
      prog19BA (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) eff19BA) :=
  Graded.proof_prog1_der μ

/-- (T1′) in the partial mode, on the program: every hypothesis of `CDerOn.run_triple_model` holds
of the standard model.  From the empty heap, beside any heap, no run of the scheduler faults, and
at an exit every thread has ended and the main thread has a part in `obs(⊤, _) ∗ (v = 1 ∧ emp)`. -/
theorem Graded.prog1_run :
    (modelD16 𝔸).M.withSched.Triple (run19BA (𝔸 := 𝔸)) {emp}
      (Machine.plus (exitPostD16 ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post1D16)
        (Obs.obs ⊤ ∅))) :=
  Graded.proof_prog1_run

/-- (T1′) in the total mode, on the program: every hypothesis of `CDerOn.run_tripleTotal_model`
holds of the standard model.  Moreover no run of the scheduler diverges or is blocked. -/
theorem Graded.prog1_total :
    (modelD16 𝔸).M.withSched.TripleTotal (run19BA (𝔸 := 𝔸)) {emp} (Machine.plus (exitPostTD16 post1D16)) :=
  Graded.proof_prog1_total

end

end Std

end SSA
