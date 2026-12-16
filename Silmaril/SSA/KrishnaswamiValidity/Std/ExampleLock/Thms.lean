module

public import Silmaril.SSA.Krishnaswami9BA.Std.ExampleLock.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.Eff.Thms
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Std.ExampleLock

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/ExampleLock.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx9BA (thrD16 𝔸)}

/-- The child, in each mode: from `obs(1, ∅) ∗ lock_½(ℓ, x ↦ −)` it exits with the same. -/
theorem Graded.child2_der (μ : Mode) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit, Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfFD16.wk.assn) Fx.one)
      child29BA ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfFD16.assn) eff2c9BA) :=
  Graded.proof_child2_der μ

/-- The main thread after its `acquire` and the rule `∃`, over the value `v'` of the cell. -/
theorem Graded.rest2W_der (μ : Mode) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (LTyRD16.wk (LTyRD16.wk (LTyRD16.wk (LTyRD16.wk (.arr (Ty.base SBase.val)
        ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2D16) Fx.one)))))
      rest2W9BA
      ((liftAD16 (thrD16 𝔸) (ptD16 (.var (.s (.s (.s .z)))) (.var .z))).star
        (((Ref.obsAD16 (thrD16 𝔸) _ ⊤ (insert 0 ∅)).star
          (heldAD16 (1 / 2) half_pos' half_le_one (.var (.s (.s .z))) lockRD16.wk.wk.wk)).star
          (handleD16 (.var (.s .z)) halfFD16.wk.wk)))
      (Fx.both Fx.one (Fx.both Fx.nbOnly (Fx.both Fx.none
        (Fx.both Fx.nbOnly (Fx.both Fx.detNb Fx.one)))))) :=
  Graded.proof_rest2W_der μ

/-- The program, in each mode: from `obs(⊤, ∅)` it exits with `obs(⊤, ∅) ∗ emp`. -/
theorem Graded.prog2_der (μ : Mode) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr (Ty.base SBase.val) ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2D16) Fx.one)
      prog29BA (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) eff29BA) :=
  Graded.proof_prog2_der μ

/-- (T1′) in the partial mode, on the program: every hypothesis of `CDerOn.run_triple_model` holds
of the standard model.  From the empty heap, beside any heap, no run of the scheduler faults, and
at an exit every thread has ended and the main thread has the part `emp`. -/
theorem Graded.prog2_run :
    (modelD16 𝔸).M.withSched.Triple (run29BA (𝔸 := 𝔸)) {emp}
      (Machine.plus (exitPostD16 ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2D16)
        (Obs.obs ⊤ ∅))) :=
  Graded.proof_prog2_run

/-- (T1′) in the total mode, on the program: every hypothesis of `CDerOn.run_tripleTotal_model`
holds of the standard model.  Moreover no run of the scheduler diverges or is blocked. -/
theorem Graded.prog2_total :
    (modelD16 𝔸).M.withSched.TripleTotal (run29BA (𝔸 := 𝔸)) {emp} (Machine.plus (exitPostTD16 post2D16)) :=
  Graded.proof_prog2_total

end

end Std

end SSA
