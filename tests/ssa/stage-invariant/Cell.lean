module

import Silmaril.SSA.KrishnaswamiStageInvariant.Thread.PoolLazyS4Frame.Thms
import all tests.ssa.«forward-guard».Return

/-! Apply Neel Krishnaswami's frame lemma to collection on the standard
heap. Independent Silmaril client. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.Vcf4d4394.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.V2e3b0cdc.SC.Pool.Examples
open _root_.SSA.V4e6bef02.SC.Pool.Examples
open scoped ProdAlg

noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev reserve : R := (Heap.single 9 (.num 7), (emp : R).2)

/-- Collection is not an intermediate chain link. It still lifts to
the larger part, retaining the entire singleton cell. -/
theorem collectWithFrame :
    ¬ SSA.V79f482db.SC.Pool.IsTake label ∧
    Move sem reported reserve label cleared reserve ∧ Fits sem cleared reserve := by
  have initial : FitsAt sem source reserve reserve := fitsAt_one (join_comm (join_emp reserve.1))
  have ret : Step M sem source reserve 3 ∅ ∅ reported := .ret (by simp [source, Cfg.one])
  have collect : Move sem reported emp label cleared emp :=
    .cont (by simp [reported, Cfg.putOut]) (join_emp emp) (join_emp emp)
  obtain ⟨f, join, move, fit⟩ := Move.take_frame (.inr ⟨3, (), emp, none, rfl⟩)
    collect (join_comm (join_emp reserve)) (ret.fits ⟨_, initial⟩)
  obtain rfl := join_func join (join_comm (join_emp reserve))
  exact ⟨id, move, fit⟩

end

end SSA.Vcf4d4394.SC.Pool.Examples
