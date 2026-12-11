module

public import Silmaril.Logic.Lem.Resolution.Modules.Lexical.Defs
public import Silmaril.Logic.Lem.Resolution.Modules.Thms
import Silmaril.Proofs.Logic.Lem.Resolution.Modules.Lexical.Agreement
import Silmaril.Proofs.Logic.Lem.Resolution.Modules.Lexical.Layout
import Silmaril.Proofs.Logic.Lem.Resolution.Modules.Lexical.Projection
import Silmaril.Proofs.Logic.Lem.Resolution.Modules.Lexical.Private

public section
namespace Silmaril.Logic.Lem.Elaboration.Lexical.Proofs

variable {t t' : Surface.Target} {s s' u u' : Scope} {ds : List Surface.Decl} {js : List Job}

theorem source {path : Key} {d vs sites} (h : Offered t js sites path d vs)
    (on : active t d = true)
    (stock : ∀ s span p, s.path = path → Job.install s ⟨span, d⟩ p ∉ js) :
    Ordinary path d vs := by
  cases h with
  | ordinary _ h => exact h
  | install mem => exact (stock _ _ _ rfl mem).elim
  | inactive off => rw [on] at off; cases off

theorem agree_projects {C D} (a : Projects C s ds u) (b : Projects D s' ds u')
    (path : s.path = s'.path) (start : s.exports.lexical = s'.exports.lexical)
    (req : s.requests = s'.requests)
    (visible : ImportsAgree s.path ds s.visible.lexical s'.visible.lexical)
    (offers : Agree s.path ds C D) :
    u.exports.lexical = u'.exports.lexical ∧ u.requests = u'.requests := by
  obtain ⟨_, _, h, exp, r⟩ := a
  obtain ⟨_, _, g, exp', r'⟩ := b
  rw [← path] at g
  obtain ⟨rfl, rfl⟩ := agree (transport h visible) g offers
  rw [exp, exp', start, r, r', req]
  exact ⟨rfl, rfl⟩

theorem private_value {x C} (a : Projects C s ds u) (silent : Private C s.path ds x) :
    u.exports.values.lookup x = s.exports.values.lookup x := by
  obtain ⟨_, _, h, e, _⟩ := a
  rw [← values u.exports, e, privacy h silent, values]

theorem agree_file {f reg reg' w w' v v'} (a : TypedFile t reg w f v) (b : TypedFile t' reg' w' f v')
    (imports : ∀ {k d}, Occurs d [a.name] f.decls k → ∀ p ∈ operands d,
      (p.root.val ∈ accessible reg (f.imports.map components) ↔
        p.root.val ∈ accessible reg' (f.imports.map components)) ∧
      (p.root.val ∈ accessible reg (f.imports.map components) →
        (reg.lookup p.root.val).map (·.exports.lexical) = (reg'.lookup p.root.val).map (·.exports.lexical)))
    (offers : Agree [a.name] f.decls (Offered t a.jobs none) (Offered t' b.jobs none)) :
    a.finalScope.exports.lexical = b.finalScope.exports.lexical ∧ a.finalScope.requests = b.finalScope.requests := by
  have same : a.name = b.name := Option.some.inj (a.named.symm.trans b.named)
  apply agree_projects (layout a.layout) (layout b.layout) (by change [a.name] = [b.name]; rw [same])
    (by change (Namespace.mk [a.name] [] []).lexical = (Namespace.mk [b.name] [] []).lexical; rw [same]) rfl _ offers
  intro _ _ site p hp
  rw [lookup, lookup, fileScope_lookup, fileScope_lookup]
  obtain ⟨loc, eq⟩ := imports site p hp
  by_cases h : p.root.val ∈ accessible reg (f.imports.map components)
  · simp only [ite_eq_left h, ite_eq_left (loc.mp h), Option.map_map]
    exact eq h
  · rw [ite_eq_right h, ite_eq_right (mt loc.mpr h)]

theorem exported {reg reg' f w v fs v' p k} (a : TypedFile t reg w f v)
    (tail : Files t a.register v fs reg' v') (nonempty : p ≠ []) :
    (publicNames reg').Resolves (a.name :: p) k ↔ a.finalScope.exports.lexical.Resolves p k := by
  have here : (publicNames reg').modules.lookup a.name = some a.finalScope.exports := by
    rw [publicNames_lookup, tail.keep_interface (by unfold TypedFile.register; exact List.lookup_cons_self ..)]
    rfl
  rw [Namespace.resolves_child_iff here nonempty, resolves]
  exact and_iff_right rfl

theorem hidden {x reg reg' f w v fs v' k} (a : TypedFile t reg w f v)
    (tail : Files t a.register v fs reg' v') (ok : checkPrivate [a.name] f.decls a.jobs x = true) :
    ¬(publicNames reg').Resolves [a.name, x] k := by
  have missing : a.finalScope.exports.values.lookup x = none :=
    private_value (layout a.layout) (check_private ok)
  intro h
  have result := resolves.mp ((exported a tail (p := [x]) (by simp)).mp h)
  cases result with
  | value found => rw [missing] at found; cases found
  | child _ _ rest => cases rest

end Silmaril.Logic.Lem.Elaboration.Lexical.Proofs
