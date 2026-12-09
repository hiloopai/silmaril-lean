module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Defs
public import Silmaril.Cerberus.Bmc.Cat.Closure.Rank.Thms
public import Silmaril.Cerberus.Bmc.Cat.RC11.CoherenceSupport.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Thms
import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse

open Cat ExactRf.Semantics

theorem checkedTemplates (c : CatSource.Capture) (en : Enumerator.Capture) (x : Extension)
    (link : indexed c en = true) (checked : proveTemplates c x = true) : Holds c x := by
  intro r hr
  have shaped := List.all_eq_true.mp (Bool.and_eq_true_iff.mp link).2 r hr
  have truth := List.all_eq_true.mp checked r hr
  cases ht : template c r.key r.fromAid r.toAid with
  | none => simp [shape, ht] at shaped
  | some tree =>
    have hshape : ExactRf.matchesTree c.rf.ast 56 r.term tree = true := by
      simpa [shape, ht] using (Bool.and_eq_true_iff.mp shaped).2
    rw [evalMatchedWith (algebra x) c.rf.ast 56 r.term tree hshape]
    simpa [ht] using truth

private theorem choice {n : Nat} (η : Env n) (e : V ≃ Fin n) (inverse : Fin n → Fin n) (x : Extension)
    (built : build η e inverse = some x) :
    emptyScFence η = true ∧ ∀ a, x.noThinAirClock a = (RC11.sbRf η).predecessorRank (e a) := by
  unfold build at built
  rw [Cached.evalBindings_eq] at built
  cases hb : RC11.program.evalBindings η with
  | error err => simp [hb, Except.toOption] at built
  | ok bs =>
    cases sb : bs.lookup (.ordinary "sb") with
    | none => simp [hb, sb, Except.toOption] at built
    | some rel =>
      by_cases he : emptyScFence η = true
      · simp [hb, sb, he, Except.toOption] at built
        cases built
        refine ⟨he, fun a => ?_⟩
        have same : Matrix.guard (fun i j => rel i j || η.rel .rf i j) η.active = RC11.sbRf η := by
          simp [RC11.sbRf, RC11.matrix, hb, sb, Except.toOption, SimpleExpr.eval, Env.baseRel]
        change Int.ofNat ((Matrix.guard (fun i j => rel i j || η.rel .rf i j) η.active).predecessorRank (e a)) = _
        rw [same]
        rfl
      · simp [hb, he, Except.toOption] at built

theorem constructedRank {n : Nat} (η : Env n) (e : V ≃ Fin n) (inverse : Fin n → Fin n) (x : Extension)
    (built : build η e inverse = some x) (source : RC11.OrdinaryChecks η) {a b : V}
    (edge : (RC11.sbRf η).Holds (e a) (e b)) : x.noThinAirClock a < x.noThinAirClock b := by
  simp only [(choice η e inverse x built).2]
  exact_mod_cast (RC11.sbRf η).predecessorRank_strict source.sbRf edge

theorem sourcePsc {n : Nat} (η : Env n) (e : V ≃ Fin n) (inverse : Fin n → Fin n) (x : Extension)
    (built : build η e inverse = some x) (a b : V) : (RC11.matrix η "psc").guard η.active (e a) (e b) = false := by
  apply RC11.psc_eq_false
  intro i active
  have hc := List.all_eq_true.mp (choice η e inverse x built).1 i (mem_vertices i)
  have bits : (!η.set .sc i && !η.set .f i) = true := by simpa [active] using hc
  simpa using (Bool.and_eq_true_iff.mp bits).1

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse
