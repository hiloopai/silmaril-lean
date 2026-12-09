module

import Silmaril.Cerberus.Bmc.CoreFiniteSmt.Thms
import Silmaril.Cerberus.Bmc.BaseWitness.Thms
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms

namespace Silmaril.Cerberus.Bmc.CoreFiniteSmt.Tests

open Cat Preexec PreexecCat PreexecSmt

private def memory : MemoryModel where
  PointerValue := Unit
  IntegerValue := Unit
  FloatingValue := Unit
  MemValue := Unit
  Footprint := Unit

private abbrev Expr := Core.Expr memory Unit Core.BaseType Nat
private abbrev Pure := Core.Pexpr memory Core.BaseType Nat
private def predicate : Pure := .mk [] .boolean (.sym 7)
private def ty : Pure := .mk [] .ctype (.sym 8)
private def address : Pure := .mk [] (.object .pointer) (.sym 9)
private def load : Expr := .mk [] (.action (.mk .pos (.mk .unknown () (.load ty address .relaxed))))
private def expr : Expr := .mk [] (.if_ predicate load (.mk [] (.pure (.mk [] .unit (.val .unit)))))

private def facts : CoreAdapter.Facts memory Unit Core.BaseType Nat Bool where
  leaf path _ := if path == [0] then some ⟨17, "read"⟩ else none
  condition path pe := match path, pe with
    | [], .mk _ .boolean (.sym 7) => some id
    | _, _ => none

private def deps : DependencyCandidates := ⟨[], [], []⟩
private def body : CorePreexec.Body Bool :=
  .branch id (! ·) (.action ⟨17, .pos, fun _ => true, "read"⟩) .pure
private def p : Preexecution Bool := (body.sourceInput deps).build

private theorem lowered : CoreAdapter.lowerPreexec facts expr deps = .ok p := by
  simp [CoreAdapter.lowerPreexec, CoreAdapter.lower, expr, load, CoreAdapter.certify,
    facts, predicate, p, body]
  rfl

private def metadata (q : Preexecution Bool) : Metadata q :=
  ⟨fun _ => ⟨.ordinary 1, .load .relaxed⟩, fun _ _ => false,
    ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => none, fun _ _ => false⟩⟩

private def choices : WitnessSmt.Choices (ids p).length := ⟨id, fun _ => 1⟩

private theorem noActive (w : WitnessSmt.Choices (ids p).length) :
    ¬ WitnessSmt.Passes ((metadata p).fixed true) w := by
  intro hw
  let i : Vertex p := ⟨0, by decide⟩
  have h := hw.1
  rw [BaseWitness.Witness.check, Bool.and_eq_true, Bool.and_eq_true] at h
  have hread := List.all_eq_true.mp h.1.1 i (mem_vertices i)
  have hsrc := (BaseWitness.checkRead_iff (((metadata p).fixed true).witness w)
    ((metadata p).fixed true).active i).mp hread ⟨rfl, rfl⟩
  exact Bool.noConfusion hsrc.1

-- An active read with no writer cannot pass for any selector or clock.
example : ∃ s, lowerScript facts expr deps metadata [true] = .ok s ∧ ¬ s.Sat := by
  obtain ⟨s, hs, iffPasses⟩ := sat_iff lowered metadata [true]
  refine ⟨s, hs, fun h => ?_⟩
  obtain ⟨v, hv, w, hw⟩ := iffPasses.mp h
  have he : v = true := by simpa using hv
  exact noActive w (he ▸ hw)

-- The same returned script admits the inactive read in the mixed domain.
-- Decoding keeps the supplied model and must select the inactive valuation.
example : ∃ s, lowerScript facts expr deps metadata [true, false] = .ok s ∧
    s.Holds (WitnessSmt.encode choices) ∧
    ∃ hr : @WitnessSmt.InRange (ids p).length (WitnessSmt.encode choices),
      WitnessSmt.Represents (WitnessSmt.encode choices) (WitnessSmt.decode _ hr) ∧
        WitnessSmt.Passes ((metadata p).fixed false) (WitnessSmt.decode _ hr) := by
  let s := FiniteValuations.script (metadata p) [true, false]
  have hs : lowerScript facts expr deps metadata [true, false] = .ok s := by simp [lowerScript, lowered, s, Except.map]
  have hm : s.Holds (WitnessSmt.encode choices) := by
    apply (FiniteValuations.holds_iff (metadata p) [true, false] _).mpr
    refine ⟨false, by simp, ?_⟩
    exact (WitnessSmt.script_holds_iff _ (WitnessSmt.encode_wellTyped choices)
      (WitnessSmt.encode_represents choices)).mpr ⟨rfl, [true, true, true, true, true], rfl, rfl⟩
  obtain ⟨v, _, hr, represents, passes⟩ := decode_of_holds lowered hs hm
  cases v with
  | false => exact ⟨s, hs, hm, hr, represents, passes⟩
  | true => exact (noActive _ passes).elim

end Silmaril.Cerberus.Bmc.CoreFiniteSmt.Tests
