module

public import Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms

public section
namespace Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Proofs

private theorem member (x : String) (d : Surface.Decl) : allowed x d ↔ Member x d.val := by
  constructor
  · rcases d with ⟨l, node⟩
    unfold allowed
    dsimp only
    split
    · intro; exact .modules
    · intro; exact .spec
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      exact fun h => .types h.1 h.2
    · intro h; cases h
  · rcases d with ⟨l, node⟩
    intro h
    cases h <;> simp_all [allowed]

private theorem free_iff (ns : Namespace) (x : String) : free ns x ↔
    ns.values.lookup x = none ∧ ns.modules.lookup x = none ∧ ns.fieldAt [x] = none := by
  simp only [free, Bool.and_eq_true, Option.isNone_iff_eq_none, and_assoc]

private theorem noModules (node : Surface.DeclNode) :
    ¬ moduleAction node ↔ ∀ op ps, node ≠ .modules op ps := by
  cases node <;> simp [moduleAction]

theorem eligible_iff (path : Key) (s : Scope) (x : String) : eligible path s x ↔ Origin path s x := by
  simp only [eligible, Bool.and_eq_true, beq_iff_eq, free_iff, List.all_eq_true, member,
    Bool.not_eq_true', List.any_eq_false, noModules]
  constructor
  · rintro ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩
    exact ⟨a, b, c, d, e, f⟩
  · rintro ⟨a, b, c, d, e, f⟩
    exact ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩

theorem absent {t reg w inputs path x sig} (b : Build t reg w inputs)
    (found : b.files.jobs.any (issued path x sig)) (checked : b.separated) :
    Absent b path x sig := by
  obtain ⟨j, hj, ok⟩ := List.any_eq_true.mp found
  cases j with
  | claim | definition => cases ok
  | install s d p =>
    obtain ⟨pub, allow⟩ := Bool.and_eq_true_iff.mp ok
    have eq := of_decide_eq_true pub
    subst p
    have src := (eligible_iff _ _ _).mp allow
    obtain ⟨n, ty, form, name, typed, _, mem⟩ := b.unavailableSpec hj rfl
    obtain ⟨f, hf, owner, ho, hs, block, pre, rest, _, _, pos, cursor, _⟩ := b.install_site hj
    rw [Scope.key, src.owner] at mem
    rw [src.owner] at block
    cases d; cases form
    exact ⟨mem, fun _ e => b.noImplementation checked mem e,
      s, f, hf, hs, owner, ho, block, src, pre, _, n, ty, rest, pos, cursor, name, typed⟩

end Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Proofs
