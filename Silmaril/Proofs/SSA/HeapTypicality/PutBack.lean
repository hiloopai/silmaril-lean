module

public import Silmaril.SSA.HeapTypicality.Examples.Defs
import Silmaril.SSA.HeapTypicality.Blocks.Thms
import Silmaril.Proofs.SSA.HeapTypicality.Occupied
import Silmaril.Proofs.SSA.HeapTypicality.Rigidity

/-! Derive elimination of a read followed by writing the value back. -/

public section

namespace SSA.HeapTypicality.Proofs

open Nom Ref SSA.Std Silmaril.SSA.AssertionCompleteness Examples

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

private theorem op_out {f : SEOp} (v : Tm sig .pure Γ (sig.esrc f))
    (r : RTm (model N) (sig.etrg f :: Γ) (.arr .unit) .reg) (γ : (model N).env Γ)
    {w u : Heap N} {x : (model N).ty (sig.etrg f)}
    (h : (mach N).step ⟨f, (model N).val v γ⟩ w = some {Res.mk ∅ (x, u)}) :
    (model N).M.out ((RTm.op f v r).den γ) w = (model N).M.out (r.den (γ, x)) u :=
  Machine.out_op_bind_uniq (M := (model N).M) (a := ⟨.inl f, (model N).val v γ⟩)
    (Machine.withGhost_equivariant equivariant) (Machine.withGhost_noInvent noInvent Heap.w1)
    (funSupports_cont r γ id (fun _ _ => rfl)) h

theorem putBack_eq (l : Tm sig .pure Γ (.base .loc)) (φ : Fx) :
    Der (specs N) (effects N) (.eqReg (.arr .unit (ptAny l).wk φ)
      (realize (model N) (putBack l)) (RTm.exit .unit) (ptAny l)) := by
  let P := ptAny (𝔸 := N) l
  have hp : Named P := named_iff_bounded.mpr ⟨1, by
    rintro γ w ⟨v, rfl⟩
    simp [Heap.single, Heap.empty]⟩
  have hj : Block .unit 0 0 (RTm.exit (I := model N) (Γ := Γ) .unit) := .jump _
  have hr : Block .unit 2 0 (realize (model N) (putBack l)) :=
    .op .read _ nofun (.op .write _ nofun (.jump (n := 0) (d := 0) .unit))
  refine .symmReg (HeapTypicality.complete hj hr hp (oneLive_of_le (Nat.zero_le _)) ?_ ?_)
  · intro γ w hw
    refine ⟨(model N).M.not_faults_ret, fun _ _ _ hx _ _ => ?_⟩
    obtain ⟨_, _, rfl⟩ := (model N).M.exits_ret_iff.mp hx
    exact hw
  · rintro γ _ ⟨v, rfl⟩
    let a : N := (model N).val l γ
    let arg : Tm sig .pure (.base .val :: Γ) (sig.esrc SEOp.write) := .pair (l.ren Ren.wk) (.var .z)
    let t := RTm.op (I := model N) SEOp.write arg (RTm.exit .unit)
    have er := op_out (f := .read) l t γ (readAt standard_specified (single_val_self a v))
    have ev : (model N).val arg (γ, v) = (a, v) := by
      simp only [arg, Model.val, Model.var, Model.val_ren, a]
      exact congrArg (fun δ => ((model N).val l δ, v)) ((model N).renEnv_wk (A := .base .val) γ v)
    have ew := writeAt standard_specified (single_val_self a v) v
    rw [set_single, ← ev] at ew
    exact (er.trans (op_out (f := .write) arg (RTm.exit .unit) (γ, v) ew)).symm

end SSA.HeapTypicality.Proofs
