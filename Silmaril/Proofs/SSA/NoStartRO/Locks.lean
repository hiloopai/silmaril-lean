module

public import Silmaril.SSA.RunEffectStarts.Lock.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Fml.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ValidTot.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms
public import Silmaril.SSA.NoStartRO.Example.Defs
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.Model.Thms

/-! The two exact formula parts and the denotation of the standard region. -/

public section

namespace SSA.NoStartRO.Example.Proofs

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom Pool SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] (a : A)
  {q : LPart A (Heap A) (thr A).Fml}

theorem mem_left : q ∈ pre.sat (left a) ↔ q = before a :=
  ⟨fun h => Prod.ext h.1 h.2, fun e => e.symm ▸ ⟨rfl, rfl⟩⟩

theorem mem_right : q ∈ pre.sat (right a) ↔ q = after a :=
  ⟨fun h => Prod.ext h.1 h.2, fun e => e.symm ▸ ⟨rfl, rfl⟩⟩

theorem mem_out (γ : (model A).env Γ) (x : (model A).lab K) :
    q ∈ out.at γ x ↔ q = after γ.1.2 :=
  ⟨fun h => Prod.ext h.1 h.2, fun e => e.symm ▸ ⟨rfl, rfl⟩⟩

theorem different : before a ≠ after a := by
  intro eq
  have key := congrArg (fun q : LPart A (Heap A) (thr A).Fml => q.1.2.2.1.val a) eq
  change (FMap.single a (LCell.full false (inner a))).val a =
    (FMap.single a (LCell.full false (⟨.emp, 0⟩ : SSA.Std.Fml A))).val a at key
  simp only [FMap.val_single_self, Option.some.injEq] at key
  cases congrArg (fun c : LCell (SSA.Std.Fml A) => c.fml.body) key

theorem post_empty (x : (model A).lab K) : strengthened.at (left a) x = ∅ := by
  rw [strengthened, LTyR.at_seq, LTyR.at_star, LTyR.at_and]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro q ⟨u, _, ⟨exit, inv⟩, _⟩
  exact different a (((mem_left a).mp inv).symm.trans ((mem_out _ _).mp exit))

private theorem tag_value (γ : (model A).env Γ) :
    (model A).val ((Tm.var (ε := .pure) .z).lg (c := Comp.all Γ)) γ = γ.2 :=
  val_var_z γ

private theorem lock_value (γ : (model A).env (.unit :: Γ)) :
    (model A).val ((Tm.var (ε := .pure) (.s (.s .z))).lg (c := (Comp.all Γ).c (A := .unit))) γ = γ.1.1.2 :=
  (val_var_s _ γ).trans ((val_var_s _ γ.1).trans (val_var_z γ.1.1))

theorem den_left : program.den (left a) = destroyN a (Tree.ret ()) := by
  unfold program
  erw [CTm.den, tag_value (left a)]
  change (CTm.destroy (.var (.s (.s .z))) (.app .stoup .unit) :
    CTm (thr A) (.unit :: Γ) (Comp.all Γ).c K .reg).den (left a, ()) = _
  erw [CTm.den_destroy, lock_value (A := A) (left a, ())]
  rfl

theorem den_right : program.den (right a) = Tree.ret () := by
  unfold program
  erw [CTm.den, tag_value (right a)]
  rfl

theorem no_start (D : Finset A) :
    ¬ HasStart (model A).sig Unit (thr A).sem D (before a).1 := by
  intro st
  have full : Join emp (cell (Heap A) a (LCell.full false (inner a))) (before a).1 :=
    join_comm (join_emp _)
  obtain ⟨_, r, mem, _, j⟩ := st.free_compatible full
  obtain rfl : r = (after a).1 := mem
  have outerKey := cell_full_sub ((Sub.of_join_right full).trans (Sub.of_join_left j))
  have innerKey := cell_full_sub (Sub.of_join_right j)
  cases congrArg (fun c : LCell (SSA.Std.Fml A) => c.fml.body) (Option.some.inj (outerKey.symm.trans innerKey))

theorem fits (D : Finset A) :
    HasStart (model A).sig Unit (thr A).sem D (after a).1 :=
  RunEffects.Starts.hasStart_withLock (w := emp) (v := emp) (ℓ := a) (sem := (thr A).sem)
    (R := ⟨.emp, 0⟩) (thr_precise _) rfl (join_emp emp)

theorem thread_total : (scTot (thr A)).ValidReg out program pre := by
  rintro ⟨⟨⟨⟩, a⟩, ⟨⟩ | ⟨⟩⟩ q mem D _ known m O _
  · obtain rfl := (mem_left a).mp mem
    change SafePT (out.at (left a)) D (program.den (left a)) (before a) m O
    rw [den_left]
    have key : a ∈ D := by
      apply known
      rw [before, supp_cell]
      exact Finset.mem_insert_self ..
    refine Machine.safeDTot_destroyRev (Rf := inner a)
      (supports_destroyN key (by intro π _; rw [Tree.smul_ret])) (join_comm (join_emp _)) ?_
    intro r inv p j
    obtain rfl : r = (after a).1 := inv
    obtain rfl := join_func j (join_comm (join_emp _))
    exact Machine.safeDTot_retRev (by intro π _; rw [Tree.smul_ret])
      ⟨(mem_out _ _).mpr rfl, fun _ => rfl⟩
  · obtain rfl := (mem_right a).mp mem
    change SafePT (out.at (right a)) D (program.den (right a)) (after a) m O
    rw [den_right]
    exact Machine.safeDTot_retRev (by intro π _; rw [Tree.smul_ret])
      ⟨(mem_out _ _).mpr rfl, fun _ => rfl⟩

end SSA.NoStartRO.Example.Proofs
