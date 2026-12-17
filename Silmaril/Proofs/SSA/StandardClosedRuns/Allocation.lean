module

public import Silmaril.SSA.StandardClosedRuns.Equations.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitOut.Thms

/-! A single invocation of Neel Krishnaswami's allocation example at an empty reservation. -/

public section

namespace SSA.StandardClosedRuns.Proofs

open Nom SepAlg Designated Designated.Ref Designated.SC Designated.SC.Std
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

private abbrev resultTy : SSA.Std.sigD16.LTy := .arr (.base .val)

private noncomputable def invoke
    (f : Pool.Fill A (model A).sig (thr A).Fml (regHoles (model A) [] resultTy)) :
    (thr A).Tr ((model A).lab resultTy) :=
  f PUnit.unit (.unit, .obs ⊤ ∅)

private theorem test :
    V4b3f8f5b.SC.Pool.HoledRuns (model A).Mt (thr A).sem
      (regTy lty7 (Designated.Ref.obsA (thr A) [] ⊤ ∅)) invoke (fun _ => Set.univ)
      (fun _ => ∅) ∅ (SSA.Std.statePart emp) := by
  refine .hole (ty := regTy lty7 (Designated.Ref.obsA (thr A) [] ⊤ ∅))
    (k := PUnit.unit) (γ := (.unit, .obs ⊤ ∅))
    (join_emp (emp : Part A (Heap A) (thr A).Fml)) ⟨rfl, rfl⟩
    (show supp ((.unit, .obs ⊤ ∅) : (model A).env [] × Obs) ⊆ ∅ from supp_subset (fun _ _ => rfl))
    ?_ (fun _ => Set.subset_univ _)
  simp only [supp_emp, Finset.Subset.refl]

theorem prog3_outPlus (w : Heap A) :
    (model A).Mt.withSched.outPlus (run (St.init ((prog3 (𝔸 := A)).den ()).forget)) w =
      some {some (some (Res.mk ∅ (Val.num 7, w)))} := by
  have cmp := (prog3_context (A := A)).outPlus test (join_comm (join_emp w))
  have ret : (exit7 (𝔸 := A) (Γ := [])).den () = Tree.ret (Val.num 7 : Val A) := by
    simp only [exit7, CTm.den]
    rw [Interpretation.val_lg]
    exact congrArg Tree.ret (val_numT 7 (𝔸 := A) (Γ := []) ())
  change (model A).Mt.withSched.outPlus (run (St.init ((prog3 (𝔸 := A)).den ()).forget)) w =
    (model A).Mt.withSched.outPlus (run (St.init ((exit7 (𝔸 := A) (Γ := [])).den ()).forget)) w at cmp
  rw [cmp, ret, Tree.forget_ret, Machine.outPlus, Pool.out_sched_ret mt_equivariant]
  have done : (St.init (Tree.ret (Val.num 7 : Val A) : Tree (thrSig A (model A).sig).R (Val A))).Done
      (Val.num 7) := by
    refine ⟨Tree.fs_val (s := ∅) (fun π _ => Tree.smul_ret π _), fun _ _ h => ?_⟩
    change FMap.empty.val _ = some _ at h
    cases h
  rw [run_done done]
  simp [Machine.not_blocked_ret']

end SSA.StandardClosedRuns.Proofs
