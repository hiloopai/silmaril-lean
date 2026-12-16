module

public import Silmaril.Proofs.SSA.BasePreservation.DiscardName.Parallel
public import Silmaril.Proofs.SSA.BasePreservation.DiscardName.Expand

/-! Test the proposed congruence by blocking just the spelling
that starts with a label binding. -/

public section

namespace SSA.BasePreservation.DiscardName.Proofs
open Ref Nom SSA.Std BaseStructure Escape SepAlg
open Parallel (beside exit)
open scoped ProdAlg

variable (N : Type) [DecidableEq N] [Infinite N]

private theorem returns (left : Bool) :
    ¬ Proven (.eqReg (exit N) (beside left (wrapped N)) (Parallel.stuck N [] Limits.out) .emp) := by
  intro d
  have valid := Der.sound equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ h => h.elim) d
  have agree := valid.2.2 () emp rfl emp emp (join_emp emp)
  have eq : (beside left (wrapped N)).den () = Tree.ret () := by
    cases left
    · exact Parallel.pair_tree false true ()
    · exact Parallel.pair_tree true false ()
  rw [eq] at agree
  have e := ((Machine.out_eq_iff.mp agree).2 ((model N).M.not_faults_ret)).1
  obtain ⟨_, _, _, he, _⟩ := (e _).mp ⟨∅, (), emp, .ret _ _, rfl⟩
  obtain ⟨_, y, _⟩ := he.of_bind (Machine.withGhost_equivariant equivariant)
    (supports_inhale (Γ := []) (A := .zero) .bot ()) ∅
  exact y.elim

theorem no_parallel_eq (left : Bool) :
    ¬ Proven (.eqReg (exit N) (beside left (.new (wrapped N).wk)) (beside left (wrapped N)) .emp) := by
  intro h
  apply returns N left
  apply Der.transReg h.symmReg
  cases left
  · exact Parallel.Test.right.check h
  · exact Parallel.Test.left.check h

theorem comparable (left : Bool) :
    Proven (.eqReg (exit N) (.new (wrapped N).wk) (wrapped N) .emp) ∧
      Proven (.reg .part (exit N) (beside left (.new (wrapped N).wk)) .emp Fx.none) ∧
      Proven (.reg .part (exit N) (beside left (wrapped N)) .emp Fx.none) := by
  have d : Proven (.reg .part (exit N) (wrapped N) .emp Fx.one) :=
    .sletReg .stoup (.app .stoup .unit (Fx.le_refl _))
  have h : Proven (wk Addr (.reg .part (exit N) (wrapped N) .emp Fx.one)) :=
    .sletReg .stoup (.app .stoup .unit (Fx.le_refl _))
  have ht : (wrapped N).Thr := by
    intro γ
    have : (wrapped N).den γ = Tree.ret () := Tree.ret_bind _ _
    rw [this]
    exact Machine.Acts.ret _ _
  obtain ⟨a, e⟩ := of_wk d h
  exact ⟨e, (Parallel.beside_iff left ((thread _).mpr ht)).mpr (.subEffectReg a (Fx.le_none _)),
    (Parallel.beside_iff left ht).mpr (.subEffectReg d (Fx.le_none _))⟩

end SSA.BasePreservation.DiscardName.Proofs
