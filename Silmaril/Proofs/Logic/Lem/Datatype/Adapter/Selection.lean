module

public import Silmaril.Logic.Lem.Datatype.Adapter.Observation.Defs
import Silmaril.Logic.Lem.Resolution.Thms

/-! # Visible value prefixes exclude qualified globals and constructors -/

namespace Silmaril.Logic.Lem.Datatype.Adapter.Proofs
open Elaboration

private theorem notLonger {ns : Namespace} {xs k y ys key}
    (h : ns.Resolves xs k) : ¬ns.Resolves (xs ++ y :: ys) key := by
  induction h with
  | value h =>
    simp only [List.cons_append, List.nil_append]
    intro bad
    cases bad with
    | child no _ _ => simp [h] at no
  | @child _ _ _ xs _ hv m _ ih =>
    simp only [List.cons_append]
    intro bad
    generalize eq : xs ++ y :: ys = zs at bad
    cases bad with
    | value z => simp [hv] at z
    | child _ n rest => cases Option.some.inj (m.symm.trans n); exact ih (eq.symm ▸ rest)

private theorem found {test p xs q r} (h : FirstPrefix test p xs q r) :
    test q = true ∧ q.root = p.root := by
  induction h with
  | here ok => exact ⟨ok, rfl⟩
  | next _ _ ih => exact ih

public theorem unqualified {ns ls p} (h : Selection ns ls (.ident p)) :
    p.rest ≠ [] ∧ (ls.finIdxOf? p.root.val = none →
      (∀ k, ¬ns.Resolves (components p) k) ∧ ctorKey ns p = none) := by
  cases h with
  | @path _ q r h =>
    have tokens : components p = components q ++ components r := by
      simpa only [components, List.map_append, List.map_cons, List.map_nil, List.nil_append,
        List.cons_append] using congrArg (List.map (fun n : Surface.Name => n.val)) h.tokens
    have nonempty : p.rest ≠ [] := by
      intro empty
      rw [empty] at h
      cases h
    refine ⟨nonempty, fun free => ?_⟩
    obtain ⟨vis, root⟩ := found h
    have no := List.finIdxOf?_eq_none_iff.mp free
    simp [valuePrefix, root, no] at vis
    cases eq : ns.resolve p.root.span (components q) with
    | error e => rw [eq] at vis; cases vis
    | ok key =>
      have missing : ∀ k, ¬ns.Resolves (components p) k := fun _ =>
        tokens.symm ▸ notLonger key.property
      refine ⟨missing, ?_⟩
      cases hk : ctorKey ns p with
      | none => rfl
      | some k => exact (missing k (Namespace.constructorAt_resolves hk)).elim

public theorem unique_terminal {ns ls e x y}
    (l : Relation.ReflTransGen (Projects ns ls) e x) (lx : Projects.Terminal ns ls x)
    (r : Relation.ReflTransGen (Projects ns ls) e y) (ry : Projects.Terminal ns ls y) : x = y := by
  have single : Relator.RightUnique (Projects ns ls) := by
    intro _ _ _ a b
    exact congrArg Subtype.val (Option.some.inj (a.found.symm.trans b.found))
  rcases Relation.ReflTransGen.total_of_right_unique single l r with h | h
  · exact h.cases_head.resolve_right fun ⟨_, step, _⟩ => lx _ step
  · exact (h.cases_head.resolve_right fun ⟨_, step, _⟩ => ry _ step).symm

open Core
variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {δ : Shape.Locals Γ} {k : Ty ps.length}

private theorem step_grouping {e x} (step : Projects ns ls e x) (amb : ¬TupleShape.clear k) :
    Shape.Grouping w ns ps ls Γ δ e k ↔ Shape.Grouping w ns ps ls Γ δ x k := by
  have same {v} (alt : Projects ns ls e v) : v = x :=
    congrArg Subtype.val (Option.some.inj (alt.found.symm.trans step.found))
  cases step with
  | value path =>
    refine ⟨?_, .valuePath (.value path)⟩
    intro h
    have un := unqualified (Selection.path path)
    cases h with
    | clear c => exact (amb c).elim
    | localKey _ bare _ => exact (un.1 bare).elim
    | globalKey _ free hk _ _ _ => exact ((un.2 free).1 _ hk).elim
    | indexedKey free hk _ => exact ((un.2 free).1 _ hk.resolves).elim
    | valuePath other h => exact same other ▸ h
  | field path =>
    refine ⟨?_, .fieldPath (.field path)⟩
    intro h
    cases h with
    | clear c => exact (amb c).elim
    | field last _ _ => exact (last _ (.field path)).elim
    | fieldPath other h => exact same other ▸ h

public theorem ordinary {p key entry} (path : ns.Resolves (components p) key)
    (found : w.lookup key = some entry) (id) (h : IndexedName w ns p id) : False := by
  cases path.unique h.resolves
  cases found.symm.trans h.exclusive

public theorem indexed_key {p id} (idx : IndexedName w ns p id) (free : ls.finIdxOf? p.root.val = none)
    (amb : ¬TupleShape.clear k) :
    Shape.Grouping w ns ps ls Γ δ (.ident p) k ↔
      Pattern.Linker.Keys.Domains w ns p (resultType k) (argumentTypes k) := by
  constructor
  · intro g
    cases g with
    | clear c => exact (amb c).elim
    | localKey hit _ _ => cases free.symm.trans hit
    | globalKey _ _ path hit _ _ => exact (ordinary path hit _ idx).elim
    | indexedKey _ _ grouped => exact grouped
    | valuePath h _ =>
      cases h with
      | value path => exact (((unqualified (Selection.path path)).2 free).1 _ idx.resolves).elim
  · exact .indexedKey free idx

public theorem projection_iff {e src p}
    (splits : Relation.ReflTransGen (Projects ns ls) e (.field src p))
    (last : Projects.Terminal ns ls (.field src p)) (amb : ¬TupleShape.clear k) :
    Shape.Grouping w ns ps ls Γ δ e k ↔
      ∃ a, Shape.Grouping w ns ps ls Γ δ src.val a ∧ Pattern.Linker.Keys.Selects ns p a k := by
  induction splits using Relation.ReflTransGen.head_induction_on with
  | refl =>
    constructor
    · intro h
      cases h with
      | clear c => exact (amb c).elim
      | fieldPath split _ => exact (last _ split).elim
      | field _ h sel => exact ⟨_, h, sel⟩
    · rintro ⟨a, h, sel⟩
      exact .field last h sel
  | head step _ ih => exact (step_grouping step amb).trans ih

end Silmaril.Logic.Lem.Datatype.Adapter.Proofs
