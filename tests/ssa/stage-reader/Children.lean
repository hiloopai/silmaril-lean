module

import Silmaril.SSA.StageReader.Thms
import all tests.ssa.«stage-valid».Sound
import all tests.ssa.«stage-valid».Feedback
import all tests.ssa.«stage-valid».Fork
import all tests.ssa.«stage-link».Binding
import all tests.ssa.«stage-link».Suffix

/-! When does reading preserve divergence? Neel Krishnaswami’s standard SC heap. -/

namespace SSA.Pool.StageReader.Client

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding
open SSA.Pool.StageLink.Binding renaming body → original
open SSA.Pool.StageValid.Client.Fork
open scoped Pointwise ProdAlg
noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev A := Env.lazyOf M Std.Fml.sem E ∅ (fun (_ : Y) _ _ => False) F
abbrev noReturn (_ : Z) : Code Y := ⊥

/-- In the valid suffix the live peer really allocates. Reading by any
continuation preserves that step, the exposed bottom and the later marks. -/
theorem readChild (d : Z → Code Y) :
    ∃ ρ v r, PRel (Cont d) NoRes (rest child) ρ ∧
      (sys M Std.Fml.sem A).step (names ∪ make, ρ, .inl last) v ∧
      v.2.1.pool.val 1 = some (⊥, r) ∧ (sys M Std.Fml.sem A).Inf v := by
  obtain ⟨path, _, _, guard⟩ := survivingChild
  have empty : EmptySuffix M Std.Fml.sem L (taken child) := fun w hr => (guard w hr).1
  obtain ⟨ρ, hr, _⟩ := (read_exists_iff (rest child) d).mpr (empty _ (.refl _))
  have rel : Reading M Std.Fml.sem L d (taken child) (names ∪ make, ρ, .inl last) :=
    ⟨rfl, rfl, hr, (init.reach path).here.1.fits, empty⟩
  obtain ⟨_, r, st, bot, marks⟩ := markedAllocation
  obtain ⟨v, motion, atEnd⟩ := step (T := fun _ _ _ => False) rel st
  obtain ⟨_, read, rfl⟩ := atEnd.pool.thr bot
  rw [Tree.bot_bind] at read
  exact ⟨ρ, v, r, hr, motion, read, atEnd.inf_iff.mp marks⟩

private theorem noDiv : ¬ (sys M Std.Fml.sem L).Div (taken parent) := by
  have ids : (rest parent).pool.dom = {1} := by
    change ((insert 0 (insert 1 {0}) : Finset ℕ).erase 0) = ({1} : Finset ℕ)
    decide
  intro div
  rcases div.unfold with ⟨t, p, ht⟩ | ⟨_, st, more⟩
  · have id : t = 1 := Finset.mem_singleton.mp (ids ▸ FMap.mem_dom_of_eq_some ht)
    subst t
    exact Tree.bot_ne_ret _ (congrArg Prod.fst (Option.some.inj (ht.symm.trans (untouched parent))))
  cases st with
  | @mk D σ σ' q t B N w hw st _ =>
    have id : t = 1 := Finset.mem_singleton.mp (ids ▸ st.mem_pool)
    subst t
    obtain ⟨_, _, rfl⟩ := st.ret_inv (untouched parent)
    have clear : (((rest parent).dropThr 1).putOut 1 answer emp).pool.dom = ∅ := by
      change (rest parent).pool.dom.erase 1 = ∅
      rw [ids, Finset.erase_singleton]
    rcases more.unfold with ⟨_, _, ht⟩ | ⟨_, st, _⟩
    · exact Finset.notMem_empty _ (clear ▸ FMap.mem_dom_of_eq_some ht)
    cases st with
    | mk _ st _ => exact Finset.notMem_empty _ (clear ▸ st.mem_pool)

/-- Even at a reachable collection of a sound round, a peer that can
return distinguishes step-only divergence before and after reading. -/
theorem changesDiv :
    Sound M Std.Fml.sem L (entry parent) ∧ (sys M Std.Fml.sem L).Reach (entry parent) (taken parent) ∧
    (rest parent).out = FMap.empty ∧ ¬ EmptySuffix M Std.Fml.sem L (taken parent) ∧
    ¬ (sys M Std.Fml.sem L).Div (taken parent) ∧
    ∃ ρ, PRel (Cont noReturn) NoRes (rest parent) ρ ∧
      (sys M Std.Fml.sem A).Div (names ∪ make, ρ, .inl last) := by
  obtain ⟨sound, path, clear, _, st, result⟩ := soundRefills
  have refills : ¬ EmptySuffix M Std.Fml.sem L (taken parent) := by
    intro h
    rw [h _ (.step st)] at result
    cases result
  obtain ⟨ρ, hr, _⟩ := (read_exists_iff (rest parent) noReturn).mpr clear
  obtain ⟨_, read, rfl⟩ := hr.thr (untouched parent)
  rw [Tree.ret_bind] at read
  exact ⟨sound, path, clear, refills, noDiv, ρ, hr, Sys.Div.of_bot ⟨1, emp, read⟩⟩

end
end SSA.Pool.StageReader.Client
