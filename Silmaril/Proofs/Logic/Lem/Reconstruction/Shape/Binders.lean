module

public import Silmaril.Logic.Lem.Reconstruction.Shape.Grouping

public section
namespace Silmaril.Logic.Lem.Reconstruction.Shape.Proofs
open Core Elaboration
open Elaboration.Shape (Grouping armNames armBinder localRow Projected DoScope ArmScopes Locals)
open Pattern.Linker.Keys (Projects)
variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {δ : Locals Γ} {p : Surface.Pattern} {x : Surface.Name} {ann : Option Surface.Ty}
    {a : Ty ps.length} {d : TupleShape.Key a} {e : Surface.Expr} {b : Ty ps.length}

private theorem binderNames (h : simple p = some (x, ann)) (free : ns.constructorAt [x.val] = none) :
    armNames w ns ls p = [x.val] ∧ Projects w ns ps p (some a) x.val a := by
  unfold simple at h
  split at h <;> cases h
  all_goals
    constructor
    · simp [armNames, Pattern.Expression.namesWith, armBinder, free]
    · first | exact .name | exact .typed .name | exact .paren .name

private theorem single (h : simple p = some (x, ann)) (free : ns.constructorAt [x.val] = none) :
    ArmScopes w ns ps ⟨ls, Γ, δ⟩ d.val [(p, e)]
      (fun _ => ⟨x.val :: ls, Γ.push a, δ.push a (some d)⟩) := by
  refine ⟨Nat.zero_lt_succ _, d.property.1, ?_⟩
  intro i
  have : i = 0 := Fin.fin_one_eq_zero i
  subst i
  change Projected w ns ps p d.val (armNames w ns ls p) _ _
  obtain ⟨names, proj⟩ := binderNames (w := w) (ls := ls) (a := d.val) h free
  rw [names]
  obtain ⟨k, valid, rfl⟩ := d
  exact .cons valid proj .nil

theorem lambda {name rest} (dom : DomainIn ns ps p name a) (free : ns.constructorAt [name] = none)
    (h : Grouping w ns ps (name :: ls) (Γ.push a) (δ.push a (some d)) (curry rest e).val b) :
    Grouping w ns ps ls Γ δ (.lambda (p :: rest) e) (.arr d.val b) := by
  obtain ⟨n, t, ok, rfl, _⟩ := dom
  refine .parameter (.functionRows (single ok free) ?_)
  intro i
  have : i = 0 := Fin.fin_one_eq_zero i
  subst i
  exact h

private theorem strip (h : Grouping w ns ps ls Γ δ (annotate ann e).val b) :
    Grouping w ns ps ls Γ δ e.val b := by
  cases ann with
  | none => exact h
  | some t =>
    change Grouping w ns ps ls Γ δ (.typed e t) b at h
    cases h with
    | clear ok => exact .clear ok
    | typed _ ok => exact ok

theorem binding {v rhs} (found : bindingRhs v = some (x, rhs)) (free : ns.constructorAt [x.val] = none)
    (val : Grouping w ns ps ls Γ δ rhs.val d.val)
    (body : Grouping w ns ps (x.val :: ls) (Γ.push a) (δ.push a (some d)) e.val b) :
    Grouping w ns ps ls Γ δ (.letIn v e) b := by
  have row : ∃ t, simple (localRow ns v).1 = some (x, t) ∧
      Grouping w ns ps ls Γ δ (localRow ns v).2.val d.val := by
    unfold bindingRhs at found
    unfold localRow Pattern.Expression.localBindingWith
    cases caseHead : v.head with
    | value p =>
      simp only [caseHead] at found
      cases test : simple p with
      | none => simp [test] at found
      | some n =>
        obtain ⟨name, t⟩ := n
        simp [test] at found
        obtain ⟨rfl, rfl⟩ := found
        exact ⟨t, rfl, strip val⟩
    | function y qs =>
      simp [caseHead] at found
      obtain ⟨rfl, rfl⟩ := found
      simp only [components, List.map_nil, free, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact ⟨none, rfl, val⟩
  obtain ⟨_, h, v⟩ := row
  refine .binding (.matchRows v (single h free) ?_)
  intro i
  have : i = 0 := Fin.fin_one_eq_zero i
  subst i
  exact body

end Silmaril.Logic.Lem.Reconstruction.Shape.Proofs
