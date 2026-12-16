module

public import Silmaril.Proofs.SSA.BasePreservation.Parallel.Beside
import Silmaril.SSA.Krishnaswami.Par.ChInter.Thms

/-! The two independent identity bindings give four distinct equation
classes in Neel Krishnaswami's base system, all with the very same tree. -/

@[expose] public section

namespace SSA.BasePreservation.Parallel.Proofs
open Ref Nom SSA.Std BaseStructure Escape Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy} {p : sig.CTy}
  {A B : sig.Ty}

open SepAlg
open scoped ProdAlg

theorem jump_equation (a b : Bool) : LEqv (jump (Γ := Γ) a) (jump b) := by
  have e : LEqv (jump (Γ := Γ) true) (jump false) := .slet_beta _ _
  cases a <;> cases b <;> first | exact .refl _ | exact e | exact e.symm

theorem jump_base (a b : Bool) :
    Proven (.eqReg (exit N) (embed (model N) (jump a)) (embed (model N) (jump b)) .emp) := by
  have h : Proven (.reg .part (exit N) (now (N := N)) .emp Fx.one) :=
    .app .stoup .unit (Fx.le_refl _)
  have e : Proven (.eqReg (exit N) (embed (model N) (jump true)) (embed (model N) (jump false)) .emp) :=
    .stoupBetaReg (.sletReg .stoup h) h
  cases a <;> cases b
  · exact .reflReg h
  · exact e.symmReg
  · exact e
  · exact .transReg e e.symmReg

private theorem jump_tree (a : Bool) (γ : (model N).env Γ) :
    (embed (model N) (jump a)).den γ = Tree.ret () := by
  cases a
  · rfl
  · exact Tree.ret_bind _ _

theorem pair_tree (a b : Bool) (γ : (model N).env []) :
    (pair N a b).den γ = Tree.ret () := by
  simp only [pair, RTm.den, jump_tree, Machine.Sched.inter_ret_ret, Tree.ret_bind]

theorem pair_type (a b : Bool) :
    Proven (.reg .part (exit N) (pair N a b) .emp Fx.none) := by
  have h : Proven (.reg .part (exit N) (now (N := N)) .emp Fx.one) :=
    .app .stoup .unit (Fx.le_refl _)
  have d := inject true (fun _ => Machine.Acts.ret _ _) h
  exact (rewrite_iff (.calcEq (jump_equation false a)) (.calcEq (jump_equation false b)) (.same _)).mp d

theorem pair_valid (a b c d : Bool) :
    (Judg.eqReg (𝓔 := HeapTypicality.effects N) (exit N) (pair N a b) (pair N c d) .emp).Valid := by
  refine ⟨valid (pair_type (N := N) a b), valid (pair_type (N := N) c d), ?_⟩
  intro γ
  rw [pair_tree, pair_tree]
  exact fun _ _ _ _ _ => rfl

private theorem distinct (a b : Bool) :
    ¬ Proven (.eqReg (exit N) (pair N a b) (stuck N [] U) .emp) := by
  intro d
  have h := (valid d).2.2 () emp rfl emp emp (join_emp emp)
  rw [pair_tree] at h
  have eq := ((Machine.out_eq_iff.mp h).2 ((model N).M.not_faults_ret)).1
  exact no_exit (N := N) (Γ := []) (l := U) () emp _
    ((eq _).mp ⟨∅, (), emp, .ret _ _, rfl⟩)

private theorem left_eq {a b c d : Bool}
    (h : Proven (.eqReg (exit N) (pair N a b) (pair N c d) .emp)) : a = c := by
  cases a <;> cases c
  · rfl
  · exact (distinct false b (test_der .left h)).elim
  · exact (distinct false d (test_der .left h.symmReg)).elim
  · rfl

private theorem right_eq {a b c d : Bool}
    (h : Proven (.eqReg (exit N) (pair N a b) (pair N c d) .emp)) : b = d := by
  cases b <;> cases d
  · rfl
  · exact (distinct a false (test_der .right h)).elim
  · exact (distinct c false (test_der .right h.symmReg)).elim
  · rfl

theorem pair_iff (a b c d : Bool) :
    Proven (.eqReg (exit N) (pair N a b) (pair N c d) .emp) ↔ a = c ∧ b = d := by
  refine ⟨fun h => ⟨left_eq h, right_eq h⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact .reflReg (pair_type _ _)

end SSA.BasePreservation.Parallel.Proofs
