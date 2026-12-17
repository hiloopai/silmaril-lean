module

import Silmaril.SSA.RunEffects.StandardExamples.Thms

/-!
# Recover the strong effect of a return after eliminating a loop

Silmaril example for Neel Krishnaswami's *ssa-v2*, 17 December 2026.
See `NOTICES/KrishnaswamiSSA`.
-/

namespace SSA.RunEffects.StandardExamples.Client

open Designated Designated.Ref Designated.SC Designated.SC.Std
open Nom SepAlg
open scoped ProdAlg

noncomputable section

private abbrev T := thr ℕ
private abbrev k : SSA.Std.sigD16.LTy := .arr .unit
private abbrev out : LTyR T.parts [] k := .arr .unit .top Fx.one
private abbrev entry : CTm T [] .nil k (.lab k) := .stoup
private abbrev ret : CTm T [] .nil k .reg := .app .stoup .unit
private abbrev pre : CAssn T [] := Assn.top.subst .unit

private theorem label : Der (.lab .part out entry out) :=
  .stoup (by simp [rules]) .part

private theorem weak : Der (.reg .part out ret pre Fx.none) :=
  .app (by simp [rules]) .part label .unit (Fx.le_none _)

private theorem strong : Der (.reg .part out (.slet entry ret) pre Fx.one) :=
  .sletReg (by simp [rules]) .part label (.app (by simp [rules]) .part label .unit (Fx.le_refl _))

-- Use the outer flag at the label and the inner flag under the binding.
example : CEqLabRuns (poolEqRuns ℕ) out (exitLoop entry) entry out :=
  sc (unfoldExit label true)

example : CEqRegRuns (poolEqRuns ℕ) out (.slet (exitLoop entry) ret) (.slet entry ret) pre :=
  sc (underSlet label weak false)

private abbrev recovered : CJudg T (eff ℕ) := .reg .part out (.slet (exitLoop entry) ret) pre Fx.one

-- The precondition holds on every input. The two tags genuinely differ.
example (q : LPart ℕ (Heap ℕ) T.Fml) : q ∈ pre.sat .unit ∧ ¬ Fx.none.det ∧ Fx.one.det :=
  ⟨trivial, id, trivial⟩

example : (scRuns T).ValidReg out (.slet (exitLoop entry) ret) pre ∧
    CEffRegR out (.slet (exitLoop entry) ret) pre Fx.one ∧ recovered.RSafe (RAV.overT ℕ) := by
  have d : Der recovered := transfer label weak strong
  have h := sc d
  exact ⟨h.1, h.2, ra trivial d⟩

local instance : SepAlg (Part ℕ (Heap ℕ) (thr ℕ).Fml) := NomSepAlg.toSepAlg ℕ

-- The pool predicate holds at an entry with a fitting observer.
example : Pool.HasStart (model ℕ).sig ((model ℕ).lab k) T.sem ∅ emp ∧
    Pool.DetR (model ℕ).Mt T.sem ∅ ((CTm.slet (exitLoop entry) ret).den .unit) emp := by
  constructor
  · refine ⟨.still _ emp, inferInstance, {0}, .unit, 0, ⟨FMap.empty, FMap.empty⟩, none,
      Finset.empty_subset _, Pool.start_still (by simp [supp_emp]) (by simp) (by simp [supp_emp]), ?_⟩
    exact ⟨_, Pool.fitsAt_closed (w := emp) (join_emp emp)⟩
  · have d : Der recovered := transfer label weak strong
    exact ((sc d).2 .det trivial .unit (emp, .none) trivial ∅
      (by simp [SSA.Std.supp_punit]) (by simp [supp_emp])).2

-- Total typings still give total safety under either interpretation.
example : CValidLabT out entry out ∧ (CJudg.lab (𝓔 := eff ℕ) .tot out entry out).RSafe (RAV.overT ℕ) := by
  have d : Der (.lab .tot out entry out) := .stoup (by simp [rules]) .tot
  exact ⟨(sc d).1, ra trivial d⟩

end

end SSA.RunEffects.StandardExamples.Client
