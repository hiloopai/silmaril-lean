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

end Silmaril.Logic.Lem.Datatype.Adapter.Proofs
