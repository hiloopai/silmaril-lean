module

public import Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Completeness.Basis

/-! Universal congruence and existential duality respect the eigenvariable of LK0. -/

@[expose] public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Completeness

open Silmaril.Logic.Isabelle.Logics.LK0
open Silmaril.Logic.Institution.Examples
open Derivations

variable {k : ℕ}

variable {p q : Formula (k + 1)} {h e : List (Formula (k + 1))}

private theorem allL (d : D (p :: h) e) : D ((Expr.all p).shift :: h) e := by
  let b := p.rename (UFOL.liftRename Fin.succ)
  apply infer (.allL [] [] b h e (.var 0))
  rw [List.forall_mem_singleton, Expr.inst_new]
  exact weakL (by simp) d

private theorem exR (d : D h (p :: e)) : D h ((Expr.ex p).shift :: e) := by
  let b := p.rename (UFOL.liftRename Fin.succ)
  apply infer (.exR [] h [] b e (.var 0))
  rw [List.forall_mem_singleton, Expr.inst_new]
  exact weakR (by simp) d

private theorem all_map (d : D [p] [q]) : D [.all p] [.all q] :=
  infer (.allR [] [.all p] [] q []) (List.forall_mem_singleton.mpr (allL d))

theorem all_congr (d : Both p q) : Both (.all p) (.all q) := ⟨all_map d.1, all_map d.2⟩

theorem ex_basis (p : Formula (k + 1)) : Both (.ex p) (.neg (.all (.neg p))) := by
  constructor
  · apply negR
    apply infer (.exL [] [.all (.neg p)] p [] [])
    exact List.forall_mem_singleton.mpr (allL (negL (ident p)))
  · apply negL
    apply infer (.allR [] [] [] (.neg p) [.ex p])
    exact List.forall_mem_singleton.mpr (negR (exR (ident p)))

end Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Completeness
