module

public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Standard
public import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter

namespace Silmaril.Logic.Lem.CrossTarget.Scheduled.Proofs
open Elaboration
variable {t : Surface.Target} {ss : Sources} {d : Spine t ss} {k : Key}

private theorem grows (a : Origin d k) : a.site.after.notes.length ≠ a.site.before.notes.length := by
  intro eq
  obtain ⟨ns, he⟩ := a.site.install.extension.notes_suffix a.site.rules
  have len := congrArg List.length he
  simp only [World.notesFor, List.length_map, List.length_append] at len
  have nil : ns = [] := List.length_eq_zero_iff.mp (by
    change a.site.after.notes.length = ns.length + a.site.before.notes.length at len
    omega)
  rw [nil, List.nil_append] at he
  have same : a.site.post = a.site.prior := congrArg
    (fun xs : List d.policy.Note => Classes.Adapter.inventory (xs.filterMap d.classes.notes.get?) a.site.scope.visible) he
  have note := a.recorded
  rw [same, a.newNote] at note
  cases note

private theorem direct {t w s span ts bs p v}
    (h : (Recursion.Source.policy t).declaration w s ⟨span, .value (.recursive ts bs)⟩ p v) :
    v.notes.length = w.notes.length := by
  rcases h with h | ⟨_, _, _, _, _, _, bad, _⟩ | ⟨_, _, _, _, _, bad, _⟩
  · obtain ⟨_, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩ := h
    rfl
  · cases bad
  · cases bad

/-- Every other recursive rule leaves the history untouched. -/
private theorem step {t w s span ts bs p v cs}
    (h : (Recursion.Source.policy t).declarationStep w s ⟨span, .value (.recursive ts bs)⟩ p v cs)
    (newNote : v.notes.length ≠ w.notes.length) :
    Recursion.Spine.Ordered.Step t w s ⟨span, .value (.recursive ts bs)⟩ p v cs ∨
    Recursion.Iteration.Step t w s ⟨span, .value (.recursive ts bs)⟩ p v cs := by
  rcases h with h | h | h | h | h | h | h
  · obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := h
    exact (newNote rfl).elim
  · exact .inl h
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h
    exact (newNote rfl).elim
  · obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := h
    exact (newNote rfl).elim
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    exact (newNote rfl).elim
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    exact (newNote rfl).elim
  · exact .inr h

private theorem ordered {t w s span ts bs p after}
    (h : Recursion.Spine.Ordered.Declares t w s ⟨span, .value (.recursive ts bs)⟩ p after)
    (std : Recursion.Source.Standard w.frame) : Recursion.Spine.Ordered.RealizedAt w s bs after := by
  obtain ⟨_, ⟨_, b, o, u, eq, _, _, rfl, cert, ok, out⟩, kids⟩ := h
  cases eq
  let _ := w.types
  exact ⟨b, o, u, rfl, out, kids, cert, ok,
    o.code.realize _ std.1 std.2 o.code.runtime_laws ((ok _ _ std.1 std.2 _).mpr rfl)⟩

private theorem saves {w s b v}
    (h : Recursion.Spine.Ordered.RealizedAt w s [b] v) :
    (v.bodyAt (s.key (Recursion.Source.name b))).isSome := by
  obtain ⟨_, o, u, eq, rfl, _⟩ := h
  cases eq
  obtain ⟨c, hc, _⟩ := w.saves (s.key (Recursion.Source.name b)) _ u
  exact Option.isSome_iff_exists.mpr ⟨c, hc⟩

private theorem batch {w s b v}
    (h : Recursion.Iteration.RealizedAt w s [b] v) :
    (v.bodyAt (s.key (Recursion.Source.name b))).isSome = false := by
  obtain ⟨_, o, p, q, eq, rfl, _⟩ := h
  cases eq
  simp [Recursion.Iteration.Plan.output, Recursion.Source.batch, World.batch, World.batchAt, World.frame,
    Recursion.Iteration.Plan.names]
  rfl

public theorem recursive (a : Origin d k) {ts b}
    (decl : a.site.decl.val = .value (.recursive ts [b])) (key : a.site.scope.key (Recursion.Source.name b) = k)
    (only : Recursion.Source.Governed d.policy (.value (.recursive ts [b]))) :
    if (a.site.after.bodyAt k).isSome then
      Recursion.Spine.Ordered.RealizedAt a.site.before a.site.scope [b] a.site.suffix.reductFrame
    else Recursion.Iteration.RealizedAt a.site.before a.site.scope [b] a.site.suffix.reductFrame := by
  have hp := a.site.policy
  have eq : a.site.decl = ⟨a.site.decl.span, .value (.recursive ts [b])⟩ :=
    congrArg (Surface.Located.mk a.site.decl.span) decl
  rw [Extension.reductFrame_eq, Extension.reductFrame_eq] at hp
  change d.policy.declaration a.site.before.frame _ a.site.decl _ a.site.after.frame ∨
    ∃ cs, d.policy.declarationStep a.site.before.frame _ a.site.decl _ a.site.after.frame cs ∧ _ at hp
  rw [eq] at hp
  rw [Extension.reductFrame_eq]
  have hn := grows a
  have on : a.site.before.rules.isSome := by rw [a.site.rules]; rfl
  rcases hp with h | ⟨cs, h, kids⟩
  · exact (hn (direct (only.1 _ _ _ _ _ h))).elim
  rcases step (only.2 _ _ _ _ _ _ h) hn with l | r
  · have ok := ordered ⟨cs, l, kids⟩ ⟨a.site.before.dataLaw on, a.site.before.listsLaw on⟩
    have saved := saves ok
    rw [key] at saved
    change (a.site.after.bodyAt k).isSome = true at saved
    rw [ite_eq_left saved]
    exact ok
  · have ok := Recursion.Iteration.Declares.realizedAt ⟨cs, r, kids⟩ (a.site.before.dataLaw on)
    have saved := batch ok
    rw [key] at saved
    change (a.site.after.bodyAt k).isSome = false at saved
    simp only [saved, Bool.false_eq_true, ↓reduceIte]
    exact ok

private theorem noCollection {D} (lib : Library.Collections.Supply D) {w s span ts bs p v}
    (h : Library.Collections.Declaration lib t w s ⟨span, .value (.recursive ts bs)⟩ p v) : False := by
  cases h with
  | op _ _ _ _ _ _ src _ _ => cases src

public theorem collections {D} (lib : Library.Collections.Supply D) {r : Rules} {ts bs}
    (eq : (Library.Collections.rules lib t).target = r.target)
    (old : Recursion.Source.Governed r (.value (.recursive ts bs))) :
    Recursion.Source.Governed ((Library.Collections.rules lib t).union r eq) (.value (.recursive ts bs)) := by
  change t = r.target at eq
  subst t
  constructor
  · rintro w s span p v (h | h)
    · exact (noCollection lib h).elim
    · exact old.1 _ _ _ _ _ h
  · rintro w s span p v cs (h | h)
    · exact h.elim
    · exact old.2 _ _ _ _ _ _ h

private theorem notSelected {s : Scope} {ts b} (ne : Recursion.Source.name b ≠ "unfoldr")
    (h : Library.Lists.Unfoldr.selected s (.value (.recursive ts [b]))) : False := by
  obtain ⟨head, _, _⟩ := b
  cases head with
  | value p => cases h
  | function x args =>
    change (s.key x.val == ["List_extra", "unfoldr"]) = true at h
    have e := congrArg List.getLast? (eq_of_beq h)
    apply ne
    simpa [Scope.key, Recursion.Source.name] using e

public theorem unfoldr {r : Rules} {ts b} (ne : Recursion.Source.name b ≠ "unfoldr")
    (eq : (Library.Lists.Unfoldr.rules t).target = r.target)
    (old : Recursion.Source.Governed r (.value (.recursive ts [b]))) :
    Recursion.Source.Governed ((Library.Lists.Unfoldr.rules t).union r eq) (.value (.recursive ts [b])) := by
  change t = r.target at eq
  subst t
  constructor
  · rintro w s span p v (h | h)
    · have sel := h.2.1
      simp only [Library.Lists.Unfoldr.accepts, Bool.and_eq_true] at sel
      exact (notSelected ne sel.1.1.1.1).elim
    · exact old.1 _ _ _ _ _ h
  · rintro w s span p v cs (h | h)
    · exact h.elim
    · exact old.2 _ _ _ _ _ _ h

end Silmaril.Logic.Lem.CrossTarget.Scheduled.Proofs
