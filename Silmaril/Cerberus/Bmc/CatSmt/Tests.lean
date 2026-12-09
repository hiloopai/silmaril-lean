module

import Silmaril.Cerberus.Bmc.Cat.RC11.Defs
import Silmaril.Cerberus.Bmc.CatSmt.Thms

namespace Silmaril.Cerberus.Bmc.CatSmt.Tests

open Cat Silmaril.Logic.Smt

-- An empty domain is false, but a listed empty conjunction is true.
example (ρ : Model) : (anyTerms []).eval [] ρ = some (.bool false) := rfl
example (ρ : Model) : (anyTerms [allTerms []]).eval [] ρ = some (.bool true) := rfl

-- Evaluation is strict even when an earlier branch is true. An integer
-- in a later conjunction prevents the entire term from evaluating.
example (ρ : Model) : (anyTerms [allTerms [], allTerms [.int 0]]).eval [] ρ = none := rfl

-- An empty assertion list still checks the declaration sorts.
example : ¬ (script [("x", .bool)] []).Holds (fun _ => .int 0) := by
  rw [script_holds_terms]
  simp [Val.hasSort]

private def decls : List (String × Ty) := [("back.rf", .bool)]
private def backRf : Term := .var "back.rf"

private def eventSet (s : BaseSet) (i : Fin 2) : Bool :=
  (s == .r && i == 0) || (s == .w && i == 1)

private def edges (rf : Bool) (r : BaseRel) (a b : Fin 2) : Bool :=
  (r == .po && a == 0 && b == 1) || (r == .rf && a == 1 && b == 0 && rf)

private def candidate (rf : Bool) : Env 2 where
  active _ := true
  visible _ := true
  set := eventSet
  rel := edges rf

-- Read 0 precedes write 1. The single symbolic cell can add write-to-read RF
-- in the opposite direction, closing the cycle forbidden by RC11's sb_rf check.
private def inputs : Inputs 2 where
  active _ := .bool true
  set s i := .bool (eventSet s i)
  rel r a b := if (r == .rf && a == 1 && b == 0) then backRf else .bool (edges false r a b)

private def terms : List Term := (compileChecks RC11.program inputs).toOption.getD []
private def fixture : Script := script decls terms
private def forcedBackRf : Script := script decls (terms ++ [backRf])

private theorem compiled : compileChecks RC11.program inputs = .ok terms := by rfl

example : compileScript RC11.program inputs decls = .ok fixture := by rfl

-- Resolving an ordinary binding's own name fails before evaluating its body.
example : compileChecks { RC11.program with bindings := [
      ⟨.ordinary "loop", .plus (.ref (.ordinary "loop"))⟩] } inputs =
    .error (.unknownName (.ordinary "loop")) := by rfl

private theorem interprets (ρ : Model) (rf : Bool) (h : ρ "back.rf" = .bool rf) :
    Interprets decls ρ inputs (candidate rf) := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro r a b
  change (if (r == .rf && a == 1 && b == 0) then Term.var "back.rf" else
    .bool (edges false r a b)).eval decls ρ = some (.bool (edges rf r a b))
  by_cases hr : (r == .rf && a == 1 && b == 0) = true
  · have hpo : (r == .po) = false := by cases r <;> simp_all
    simp [edges, hr, hpo, Term.eval, decls, h]
  · simp [edges, hr, Term.eval]

private theorem pass : RC11.program.evalChecks (candidate false) =
    .ok [true, true, true, true, true] := by rfl

-- These results are in the pinned source constraint order: coh, atomic1,
-- atomic2, sc, sb_rf. In particular sb_rf fails without a syntactic false assertion.
private theorem reject : RC11.program.evalChecks (candidate true) =
    .ok [false, true, true, true, false] := by rfl

private theorem readBool (ρ : Model) (hs : (decls.all fun d => (ρ d.1).hasSort d.2) = true) :
    ∃ rf, ρ "back.rf" = .bool rf := by
  simp [decls] at hs
  cases hv : ρ "back.rf" with
  | bool b => exact ⟨b, rfl⟩
  | int _ | bv _ _ => simp [hv, Val.hasSort] at hs

private theorem total (ρ : Model) (hs : (decls.all fun d => (ρ d.1).hasSort d.2) = true) :
    ∃ η, Interprets decls ρ inputs η := by
  obtain ⟨rf, h⟩ := readBool ρ hs
  exact ⟨candidate rf, interprets ρ rf h⟩

example : fixture.Sat := by
  let ρ : Model := fun _ => .bool false
  exact (script_sat_iff compiled total).mpr
    ⟨candidate false, ρ, interprets ρ false rfl, rfl, _, pass, rfl⟩

-- The same generated assertions, plus the symbolic cell itself as an assertion.
example : ¬ forcedBackRf.Sat := by
  rintro ⟨ρ, hs, h⟩
  have ha : forcedBackRf.asserts = fixture.asserts ++ [backRf] := by
    simp [forcedBackRf, fixture, script, Script.asserts, List.filterMap_append, List.filterMap_map,
      Function.comp_def]
  have hd : forcedBackRf.decls = decls := by
    simp [forcedBackRf, script, Script.decls, List.filterMap_append, List.filterMap_map, Function.comp_def]
  rw [hd, ha, List.all_append, Bool.and_eq_true] at h
  rw [hd] at hs
  obtain ⟨rf, hv⟩ := readBool ρ hs
  have hr : rf = true := by simpa [backRf, Term.eval, decls, hv] using h.2
  subst rf
  have hm : fixture.Holds ρ := ⟨hs, h.1⟩
  obtain ⟨_, bs, hb, hall⟩ := (script_holds_iff (interprets ρ true hv) compiled).mp hm
  rw [reject] at hb
  cases hb
  exact Bool.noConfusion hall

end Silmaril.Cerberus.Bmc.CatSmt.Tests
