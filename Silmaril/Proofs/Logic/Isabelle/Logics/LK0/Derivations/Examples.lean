module

public import Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Derivations.Natural

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Derivations

open Silmaril.Logic.Isabelle.Logics.LK0

variable {k : ℕ}

theorem all_ex (p : Formula (k + 1)) : proves [] [.all p] [.ex p] := by
  let a : Term k := .app 0 Fin.elim0
  have h : proves [] [.all p] [p.inst a] :=
    spec a (basic (a := .all p) (by simp) (by simp))
  apply infer (.exR [] [.all p] [] p [] a)
  rw [List.forall_mem_singleton]
  exact weakR (by simp) h

theorem equality_symmetry (a b : Term k) : proves [] [] [.imp (.eq a b) (.eq b a)] := by
  have he : proves [] [.eq a b] [.eq a b] := basic (a := .eq a b) (by simp) (by simp)
  have ha : proves [] [.eq a b] [.eq a a] := infer (.refl [] _ [] a []) (by simp)
  have hc := subst (p := .eq (.var 0) a.shift) he
    (by simpa [Expr.inst, Expr.subst, Expr.inst_shift] using ha)
  apply one (.impR [] [] (.eq a b) (.eq b a) [])
  simpa [Expr.inst, Expr.subst, Expr.inst_shift] using hc

theorem unique_description (a : Term k) :
    FirstOrder.system.derives []
      (FirstOrder.claim [] (.termEq (.the (.eq (.var 0) a.shift)) a)) := by
  let p := Expr.eq (.var 0) a.shift
  have inst (t : Term k) : p.inst t = .eq t a := by
    simp [p, Expr.inst, Expr.subst, Expr.inst_shift]
  have he : proves [] [] [p.inst a] := by
    rw [inst]
    exact infer (.refl [] [] [] a []) (by simp)
  have hu : proves [] [p] [p] := basic (a := p) (by simp) (by simp)
  have hd : proves [] [] [p.inst (.the p)] := infer (.the [] [] [] p a [])
    (List.forall_mem_cons.mpr ⟨he, List.forall_mem_singleton.mpr hu⟩)
  rw [inst] at hd
  exact infer (.eqReflection [] _ a) (List.forall_mem_singleton.mpr hd)

end Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Derivations
