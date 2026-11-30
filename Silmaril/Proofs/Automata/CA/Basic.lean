module

public import Silmaril.Automata.CA.Defs
import Init.Data.Int.Lemmas
import Init.Data.List.Lemmas

public section
namespace Silmaril.Automata.CA.Proofs

universe u

private theorem add_sub (p d shift : Cell) :
    (p.add d).sub shift = (p.sub shift).add d := by
  apply Prod.ext <;> simp only [Cell.add, Cell.sub] <;> omega

private theorem add_sub_cancel (p d : Cell) : (p.add d).sub d = p := by
  apply Prod.ext <;> simp [Cell.add, Cell.sub]

private theorem sub_add_cancel (p d : Cell) : (p.sub d).add d = p := by
  apply Prod.ext <;> simp [Cell.add, Cell.sub]

theorem step_translate {State : Type u} (rule : Rule State) (shift : Cell)
    (config : Config State) :
    rule.step (config.translate shift) = (rule.step config).translate shift := by
  funext p
  apply congrArg rule.update
  funext d
  exact congrArg config (add_sub p d.val shift)

theorem evolve_translate {State : Type u} (rule : Rule State) (ticks : Nat) (shift : Cell)
    (config : Config State) :
    rule.evolve ticks (config.translate shift) = (rule.evolve ticks config).translate shift := by
  induction ticks with
  | zero => rfl
  | succ ticks ih => rw [Rule.evolve, Rule.evolve, ih, step_translate]

theorem translate_toConfig (shift : Cell) (pattern : Pattern) :
    (pattern.translate shift).toConfig = pattern.toConfig.translate shift := by
  funext p
  simp only [Pattern.translate, Pattern.toConfig, Config.translate, decide_eq_decide,
    List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa only [add_sub_cancel] using hq
  · intro hp
    exact ⟨p.sub shift, hp, sub_add_cancel p shift⟩

theorem mem_candidates {rule : BinaryRule} {pattern : Pattern} {p : Cell} :
    p ∈ pattern.candidates rule ↔ ∃ d ∈ rule.offsets, p.add d ∈ pattern := by
  simp only [Pattern.candidates, List.mem_eraseDups, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨q, hq, d, hd, rfl⟩
    exact ⟨d, hd, by simpa only [sub_add_cancel] using hq⟩
  · rintro ⟨d, hd, hp⟩
    exact ⟨p.add d, hp, d, hd, add_sub_cancel p d⟩

theorem step_toConfig (rule : BinaryRule) (pattern : Pattern) :
    (pattern.step rule).toConfig = rule.toRule.step pattern.toConfig := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [Pattern.toConfig, decide_eq_true_eq, Pattern.step, List.mem_filter]
  constructor
  · exact And.right
  · intro live
    refine ⟨?_, live⟩
    by_cases candidate : p ∈ pattern.candidates rule
    · exact candidate
    · have deadInputs : (fun d : {d : Cell // d ∈ rule.offsets} =>
          pattern.toConfig (p.add d.val)) = fun _ => false := by
        funext d
        exact decide_eq_false (fun hd => candidate (mem_candidates.mpr ⟨d.val, d.property, hd⟩))
      rw [Rule.step, deadInputs, rule.quiescent] at live
      contradiction

theorem evolve_toConfig (rule : BinaryRule) (ticks : Nat) (pattern : Pattern) :
    (pattern.evolve rule ticks).toConfig = rule.toRule.evolve ticks pattern.toConfig := by
  induction ticks with
  | zero => rfl
  | succ ticks ih => rw [Pattern.evolve, Rule.evolve, step_toConfig, ih]

theorem sameCells_eq_true {left right : Pattern} :
    left.sameCells right = true ↔ left.toConfig = right.toConfig := by
  simp only [Pattern.sameCells, Bool.and_eq_true, List.all_eq_true, Pattern.toConfig,
    decide_eq_true_eq]
  constructor
  · rintro ⟨leftToRight, rightToLeft⟩
    funext p
    exact decide_eq_decide.mpr ⟨leftToRight p, rightToLeft p⟩
  · intro same
    constructor
    · intro p hp
      have h := congrFun same p
      exact (decide_eq_decide.mp h).mp hp
    · intro p hp
      have h := congrFun same p
      exact (decide_eq_decide.mp h).mpr hp

end Silmaril.Automata.CA.Proofs
