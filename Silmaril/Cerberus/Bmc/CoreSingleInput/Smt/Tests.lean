module

import Silmaril.Cerberus.Bmc.CoreSingleInput.Smt.Thms
import Silmaril.Cerberus.Bmc.BaseWitness.Thms
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms

namespace Silmaril.Cerberus.Bmc.CoreSingleInput.Smt.Tests

open Cat Preexec PreexecCat PreexecSmt
open Core.Dynamics hiding Program
open Silmaril.Logic (boolDomain)

private abbrev PE := Core.Pexpr Codec.wireModel Core.BaseType Sym
private abbrev EE := Core.Expr Codec.wireModel Unit Core.BaseType Sym
private def x : Sym := ⟨⟨[]⟩, 17, .none⟩
private def y : Sym := ⟨⟨[]⟩, 18, .none⟩
private def ty : PE := .mk [] .ctype (.sym x)
private def addr : PE := .mk [] (.object .pointer) (.sym y)
private def load : EE := .mk [] (.action (.mk .pos (.mk .unknown () (.load ty addr .relaxed))))
private def body : EE := .mk [] (.if_ (.mk [] .boolean (.sym y)) load
  (.mk [] (.pure (.mk [] .unit (.val .unit)))))
private def expr : EE := negatedLet x y [] [] [] [] body
private def deps : DependencyCandidates := ⟨[], [], []⟩
private def leaf : CoreAdapter.Path → Core.Action Codec.wireModel Unit Core.BaseType Sym → Option CoreAdapter.Leaf
  | [0, 0], _ => some ⟨17, "read"⟩
  | _, _ => none

private def out : Option (Preexecution (Fin 1 → Bool)) :=
  (ScopedBody.lowerPreexec (inputBindings x) leaf expr deps).toOption
private theorem outSome : out.isSome = true := by decide +kernel
private def p : Preexecution (Fin 1 → Bool) := out.get outSome
private theorem lowered : lower leaf expr deps = some (x, p) := by
  change out.map (fun q => (x, q)) = _
  have ho : out = some p := by simp [p]
  rw [ho]
  rfl

private def rows (q : Preexecution (Fin 1 → Bool)) : Metadata q :=
  ⟨fun _ => ⟨.ordinary 1, .load .relaxed⟩, fun _ _ => false,
    ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => none, fun _ _ => false⟩⟩

private def yes : Fin 1 → Bool := fun _ => true
private def no : Fin 1 → Bool := fun _ => false
private def w : WitnessSmt.Choices (ids p).length := ⟨id, fun _ => 1⟩
private def s := FiniteValuations.script (rows p) (boolDomain 1)
private theorem compiled : lowerScript leaf expr deps rows = some s := by
  simp [lowerScript, lowered, s]

private theorem passes_yes : WitnessSmt.Passes ((rows p).fixed yes) w := by
  let checks := RC11.program.evalChecks (((rows p).fixed yes).env w)
  have hc : (match checks with
    | .ok bs => bs == [true, true, true, true, true]
    | .error _ => false) = true := by decide +kernel
  refine ⟨by decide +kernel, [true, true, true, true, true], ?_, rfl⟩
  change checks = _
  cases he : checks with
  | ok bs => simp [he] at hc; rw [hc]
  | error _ => simp [he] at hc

private theorem fails_no (choices : WitnessSmt.Choices (ids p).length) :
    ¬ WitnessSmt.Passes ((rows p).fixed no) choices := by
  intro hw
  let i : Vertex p := ⟨0, by decide +kernel⟩
  have h := hw.1
  rw [BaseWitness.Witness.check, Bool.and_eq_true, Bool.and_eq_true] at h
  have hread := List.all_eq_true.mp h.1.1 i (mem_vertices i)
  have hsrc := (BaseWitness.checkRead_iff (((rows p).fixed no).witness choices)
    ((rows p).fixed no).active i).mp hread ⟨rfl, by decide +kernel⟩
  exact Bool.noConfusion hsrc.1

-- The feasible input that makes the bound bit true is rejected by the
-- witness checks: no source can satisfy its active read.
example : activeB p no 17 = true ∧ ¬ (FiniteValuations.script (rows p) [no]).Sat := by
  refine ⟨by decide +kernel, fun hs => ?_⟩
  obtain ⟨v, hv, choices, passes⟩ := (FiniteValuations.sat_iff (rows p) [no]).mp hs
  have eq : v = no := List.mem_singleton.mp hv
  exact fails_no choices (eq ▸ passes)

private theorem distinct : x.key ≠ y.key := by decide +kernel

-- Compute the activation from the actual returned pre-execution for every
-- input. The bound bit and this action's activation are the same observation.
private theorem activation (v : Fin 1 → Bool) : activeB p v 17 = !(v 0) := by
  have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
  have h : activeB p (fun _ => v 0) 17 = !(v 0) := by
    cases v 0 <;> decide +kernel
  exact congrArg (fun v => activeB p v 17) hv |>.trans h

-- The concrete evaluator's observable pairs are exactly the pairs realized
-- by the generated carrier and the actual lowered read activation.
example (file : Core.Dynamics.Program) (a b : Bool) :
    ConcretePair x y [] [] [] file 2 a b ↔
      ∃ v : Fin 1 → Bool, a = v 0 ∧ b = activeB p v 17 := by
  simp only [activation]
  exact concrete_pair_iff x y distinct [] [] [] file 2 (by decide) a b

private theorem sat_activation (file : Core.Dynamics.Program) :
    s.Sat ↔ ∃ (v : Fin 1 → Bool) (choices : WitnessSmt.Choices (ids p).length),
      ConcretePair x y [] [] [] file 2 (v 0) (activeB p v 17) ∧
        WitnessSmt.Passes ((rows p).fixed v) choices := by
  obtain ⟨script, hscript, hs⟩ := sat_iff (metadata := rows) lowered distinct file 2 (by decide)
  have eq := Option.some.inj (hscript.symm.trans compiled)
  simpa only [eq, activation] using hs

example (file : Core.Dynamics.Program) : ∃ script, lowerScript leaf expr deps rows = some script ∧ script.Sat :=
  ⟨s, compiled, (sat_activation file).mpr ⟨yes, w, by
    rw [activation]
    exact (concrete_pair_iff x y distinct [] [] [] file 2 (by decide) true false).mpr ⟨yes, rfl, rfl⟩,
    passes_yes⟩⟩

-- Any satisfying model for the lowered script decodes at a valuation whose
-- activation agrees with the concrete post-let environment.
private theorem decode_activation (file : Core.Dynamics.Program) {ρ : Silmaril.Logic.Smt.Model}
    (hm : s.Holds ρ) :
    ∃ (v : Fin 1 → Bool) (hr : @WitnessSmt.InRange (ids p).length ρ),
      ConcretePair x y [] [] [] file 2 (v 0) (activeB p v 17) ∧
      WitnessSmt.Represents ρ (WitnessSmt.decode ρ hr) ∧
      WitnessSmt.Passes ((rows p).fixed v) (WitnessSmt.decode ρ hr) := by
  simpa only [activation] using decode_of_holds lowered distinct file 2 (by decide) compiled hm

-- In the decoded model the read must be inactive: a true bound bit would
-- activate a read with no writer, regardless of selector or clock.
example (file : Core.Dynamics.Program) :
    ∃ hr : @WitnessSmt.InRange (ids p).length (WitnessSmt.encode w),
      ConcretePair x y [] [] [] file 2 true false ∧ activeB p yes 17 = false ∧
      WitnessSmt.Represents (WitnessSmt.encode w) (WitnessSmt.decode _ hr) ∧
      WitnessSmt.Passes ((rows p).fixed yes) (WitnessSmt.decode _ hr) := by
  have hm : s.Holds (WitnessSmt.encode w) :=
    (FiniteValuations.holds_iff (rows p) (boolDomain 1) _).mpr
      ⟨yes, Silmaril.Logic.mem_boolDomain yes,
        (WitnessSmt.script_holds_iff _ (WitnessSmt.encode_wellTyped w)
          (WitnessSmt.encode_represents w)).mpr passes_yes⟩
  obtain ⟨v, hr, hpair, hrep, hpass⟩ := decode_activation file hm
  rw [activation] at hpair
  have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
  rw [hv] at hpass
  cases he : v 0 with
  | false =>
    rw [he] at hpass
    exact (fails_no _ hpass).elim
  | true =>
    rw [he] at hpass
    exact ⟨hr, by simpa [he] using hpair, by decide +kernel, hrep, hpass⟩

-- Treating the input and the local binding as independent would wrongly
-- admit the equal-bit pair (true, true).
example (file : Core.Dynamics.Program) : ¬ ConcretePair x y [] [] [] file 2 true true := by
  intro h
  obtain ⟨v, hx, hy⟩ := (concrete_pair_iff x y distinct [] [] [] file 2 (by decide) true true).mp h
  rw [← hx] at hy
  contradiction

end Silmaril.Cerberus.Bmc.CoreSingleInput.Smt.Tests
