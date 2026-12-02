module

public import Silmaril.Logic.Milawa.Level3.Checker.Defs
import Silmaril.Logic.Milawa.Level3.Context.Thms
import Silmaril.Logic.Milawa.Level2.Thms
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level3.FixedAcceptance
import Silmaril.Proofs.Logic.Milawa.Level3.FixedWitness
import Silmaril.Proofs.Logic.Milawa.Level3.Variadic

public section

namespace Silmaril.Milawa.Level3.Proofs

private theorem fixed_member {tag : String} {s : Fixed.Schema}
    (found : fixedRuleFor tag = some s) : s ∈ Fixed.schemas := by
  unfold fixedRuleFor at found
  split at found
  · exact List.mem_of_find?_eq_some found
  · contradiction

theorem step_iff_source (ctx : Context) (method : Level1.Method) (claim : Formula)
    (premises : List Formula) (extras : Extras) :
    step ctx method claim premises extras = true ↔ SourceStep ctx method claim premises extras := by
  cases method
  case unsupported tag =>
    cases var : Variadic.ofName tag with
    | some rule =>
      simp [step, SourceStep, var, Variadic.Proofs.check_iff_source]
    | none =>
      cases fixed : fixedRuleFor tag with
      | some s =>
        have bound := List.all_eq_true.mp Fixed.schemas_bound s (fixed_member fixed)
        simp [step, SourceStep, var, fixed, Fixed.Proofs.check_iff_source bound]
      | none =>
        cases extras <;> simp [step, SourceStep, var, fixed]
  all_goals cases extras <;> simp [step, SourceStep]

mutual
  private theorem tree_source (ctx : Context) (a : Appeal) :
      checkTree ctx a = true ↔ SourceTree ctx a := by
    cases a with
    | node method claim children extras =>
      rw [checkTree, Bool.and_eq_true, step_iff_source, forest_source ctx children]
      exact ⟨fun ⟨h, hs⟩ => .node h hs, fun h => by cases h; exact ⟨‹_›, ‹_›⟩⟩

  private theorem forest_source (ctx : Context) (xs : List Appeal) :
      checkForest ctx xs = true ↔ ∀ a ∈ xs, SourceTree ctx a := by
    cases xs with
    | nil => simp [checkForest]
    | cons a xs =>
      rw [checkForest, Bool.and_eq_true, tree_source ctx a, forest_source ctx xs]
      exact ⟨fun ⟨h, hs⟩ f mem => (List.mem_cons.mp mem).elim (· ▸ h) (hs f),
        fun h => ⟨h _ (by simp), fun _ mem => h _ (List.mem_cons_of_mem _ mem)⟩⟩
end

theorem accepts_iff_source (ctx : Context) (a : Appeal) (claim : Formula) :
    level.Accepts ctx a claim ↔ SourceContext ctx ∧ SourceTree ctx a ∧ a.claim = claim := by
  change ((if checkContext ctx && checkTree ctx a then some a.claim else none) =
    some claim) ↔ _
  by_cases wrapped : (checkContext ctx && checkTree ctx a) = true
  · rw [ite_eq_left wrapped, Option.some.injEq]
    have h := Bool.and_eq_true_iff.mp wrapped
    exact ⟨fun eq => ⟨(checkContext_iff ctx).mp h.1, (tree_source ctx a).mp h.2, eq⟩,
      fun h => h.2.2⟩
  · rw [ite_eq_right wrapped]
    constructor
    · intro impossible; contradiction
    · intro h
      exact False.elim (wrapped (Bool.and_eq_true_iff.mpr
        ⟨(checkContext_iff ctx).mpr h.1, (tree_source ctx a).mpr h.2.1⟩))

theorem source_step_derives {ctx : Context} {method : Level1.Method} {claim : Formula}
    {premises : List Formula} {extras : Extras}
    (ready : SourceContext ctx) (accepted : SourceStep ctx method claim premises extras)
    (children : ∀ f ∈ premises, Level1.Derives ctx f) : Level1.Derives ctx claim := by
  cases method
  case unsupported tag =>
    cases var : Variadic.ofName tag with
    | some rule =>
      simp only [SourceStep, var] at accepted
      exact Variadic.Proofs.derives_of_source accepted.2 children
    | none =>
      cases fixed : fixedRuleFor tag with
      | some s =>
        simp only [SourceStep, var, fixed] at accepted
        obtain ⟨_, _, _, env, claimEq, premisesEq, supplied⟩ := accepted
        rw [← claimEq]
        exact Fixed.Proofs.schema_has_witness (fixed_member fixed) ready env supplied
          (by rw [premisesEq]; exact children)
      | none =>
        cases extras <;> simp only [SourceStep, var, fixed] at accepted <;> try contradiction
        exact Level2.step_derives accepted children
  all_goals
    cases extras <;> simp only [SourceStep] at accepted <;> try contradiction
    exact Level2.step_derives accepted children

private theorem tree_derives {ctx : Context} {a : Appeal} (ready : SourceContext ctx)
    (h : SourceTree ctx a) : Level1.Derives ctx a.claim := by
  induction h with
  | node accepted _ ih =>
    apply source_step_derives ready accepted
    intro f mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    exact ih p hp

theorem contract : level.Contract := by
  intro ctx a claim accepted
  obtain ⟨ready, tree, rfl⟩ := (accepts_iff_source ctx a claim).mp accepted
  exact tree_derives ready tree

end Silmaril.Milawa.Level3.Proofs
