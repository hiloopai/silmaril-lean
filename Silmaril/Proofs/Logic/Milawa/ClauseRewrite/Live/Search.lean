module

public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Assumptions.Defs

public section

namespace Silmaril.Milawa.ClauseRewrite.Live.Proofs

private theorem definitionFields_injective {a b : Definition}
    (equal : definitionFields a = definitionFields b) : a = b := by
  cases a
  cases b
  simpa [definitionFields] using equal

private theorem spine_map_injective {xs ys : List Definition}
    (equal : xs.map definitionFields = ys.map definitionFields) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at equal
    | cons b ys =>
      obtain ⟨head, tail⟩ := List.cons.inj equal
      rw [definitionFields_injective head, ih tail]

theorem definitionSpine_iff (world : World) (ctx : Context) :
    definitionSpine world ctx = true ↔ world.defs = ctx.definitions := by
  constructor
  · intro same
    exact spine_map_injective (beq_iff_eq.mp same)
  · intro same
    simp [definitionSpine, same]

mutual
  private theorem formedScoped (arity : String → Nat → Bool) (scope : String → Bool) (term : Term)
      (formed : term.wellFormed arity (fun _ => true) = true)
      (withinScope : term.wellFormed (fun _ _ => true) scope = true) :
      term.wellFormed arity scope = true := by
    cases term with
    | var name => exact withinScope
    | quote value => rfl
    | call name args =>
      simp only [Term.wellFormed, Bool.and_eq_true] at formed withinScope ⊢
      exact ⟨formed.1, argsFormedScoped arity scope args formed.2 withinScope.2⟩
    | lambda formals body args =>
      simp only [Term.wellFormed, Bool.and_eq_true] at formed withinScope ⊢
      exact ⟨formed.1, argsFormedScoped arity scope args formed.2 withinScope.2⟩
  termination_by sizeOf term

  private theorem argsFormedScoped (arity : String → Nat → Bool) (scope : String → Bool)
      (args : Arguments) (formed : args.wellFormed arity (fun _ => true) = true)
      (withinScope : args.wellFormed (fun _ _ => true) scope = true) : args.wellFormed arity scope = true := by
    cases args with
    | nil => rfl
    | cons head tail =>
      simp only [Arguments.wellFormed, Bool.and_eq_true] at formed withinScope ⊢
      exact ⟨formedScoped arity scope head formed.1 withinScope.1,
        argsFormedScoped arity scope tail formed.2 withinScope.2⟩
  termination_by sizeOf args
end

theorem definitionsGuard_of_world {world : World} {ctx : Context}
    (valid : World.valid ctx world = true) (spine : definitionSpine world ctx = true) :
    Level8.Ground.definitionsGuard ctx = true := by
  simp only [World.valid, Bool.and_eq_true] at valid
  obtain ⟨⟨shape, arity⟩, env⟩ := valid
  simp only [World.shapeOk, Bool.and_eq_true] at shape
  simp only [World.arityOk, Bool.and_eq_true] at arity
  simp only [World.envOk, Bool.and_eq_true] at env
  unfold Level8.Ground.definitionsGuard
  rw [← (definitionSpine_iff world ctx).mp spine]
  apply List.all_eq_true.mpr
  intro definition member
  have shaped := List.all_eq_true.mp shape.1.2 definition member
  have formed := List.all_eq_true.mp arity.2 definition member
  have registered := List.all_eq_true.mp env.2 definition member
  simp only [Definition.shapeOk, Bool.and_eq_true] at shaped
  have bodyArity : definition.body.wellFormed ctx.hasArity (fun _ => true) = true :=
    (Bool.and_eq_true_iff.mp formed).2
  have body := formedScoped ctx.hasArity definition.formals.contains definition.body bodyArity shaped.2
  have axiomMember : definition.equation ∈ ctx.axioms := by simpa using registered
  simp [Level8.Ground.definitionGuard, shaped.1.2, body, shaped.1.1.2, formed, axiomMember]

theorem initialContradiction_empty_iff (world : World) (terms : List Term) :
    initialContradiction world terms = some none ↔
      ∀ term ∈ terms, assumptionSeeds world term = [] := by
  induction terms with
  | nil => simp [initialContradiction]
  | cons term rest ih =>
    cases seeds : assumptionSeeds world term with
    | nil => simp [initialContradiction, seeds, ih]
    | cons seed later =>
      cases later with
      | nil =>
        cases contradiction : Level8.EqTrace.contradictionGuard seed.ends <;>
          simp [initialContradiction, seeds, contradiction]
      | cons _ _ => simp [initialContradiction, seeds]

end Silmaril.Milawa.ClauseRewrite.Live.Proofs
