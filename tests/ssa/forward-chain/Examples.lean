module

import Silmaril.SSA.KrishnaswamiForwardChain.Thms
import all tests.ssa.«unif-forward».Examples
import all tests.ssa.«lazy-back-start».Examples

/-! A standard SC heap at a forward entry. Only the set of known
real names changes. Independent application of Neel Krishnaswami's
relations. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.Vc44d1a9d.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.V2e3b0cdc.SC.Pool.Examples
open _root_.SSA.Vc314fd3e.SC.Pool.Examples
open scoped ProdAlg
noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

/-- A returning thread, a fitting empty part, and no real rest thread. -/
theorem phaseEntry :
    FwdAt M sem E owns ∅ Rs F id next 1 [] ⟨∅⟩ beginRest realState lazyState := by
  exact fwdStartOk E owns ∅ Rs F id next D source source emp old D round rfl pre pre.known
    pre.libConf pre.tkFree pre.gFree ⟨emp, fitsAt_one (join_emp emp)⟩ rfl knownReal

/-- Name 2 is spare. The state relation survives its addition, but
the older all-names clause fails with the same identity renaming. -/
theorem spareName :
    FwdAt M sem E owns ∅ Rs F id next 1 [] ⟨∅⟩ beginRest (insert 2 D, realState.2) lazyState ∧
    ¬ SSA.V79f482db.SC.Pool.FwdAt M sem E owns ∅ Rs F id next 1 [] ⟨∅⟩
      beginRest (insert 2 D, realState.2) lazyState := by
  have h := Comparison.widenKnown phaseEntry (Finset.subset_insert 2 D)
  refine ⟨h, fun earlier => ?_⟩
  have impossible := (Comparison.allNames_iff h).mp earlier 2 (Finset.mem_insert_self _ _)
  change 2 ∈ D at impossible
  exact (show 2 ∉ D by decide) impossible

end

end SSA.Vc44d1a9d.SC.Pool.Examples
