module

public import Silmaril.Formats.Xml.Sax.Defs
import all Silmaril.Formats.Xml.Sax.Defs

/-! # XML event reconstruction and root placement -/

public section

namespace Silmaril.Proofs.Formats.Xml.Sax

open Silmaril.Formats.Xml Silmaril.Formats.Xml.Sax

theorem emitOnto_append (xs ys : List Node) (es : List Event) :
    emitOnto (xs ++ ys) es = emitOnto xs (emitOnto ys es) := by
  induction xs with
  | nil => simp [emitOnto]
  | cons x xs ih =>
    cases x <;> try {simp [emitOnto, ih]}
    next e => cases e; simp [emitOnto, ih]

private theorem build_emit (xs : List Node) (es : List Event) (b : Builder) :
    (emitOnto xs es).foldl Builder.step b =
      es.foldl Builder.step ⟨b.parents, xs.reverse ++ b.rev⟩ := by
  induction xs, es using emitOnto.induct generalizing b <;>
    simp_all [emitOnto, Builder.step, Leaf.node, Tag.element]

theorem forest_emit (xs : List Node) : forest (emitFragment xs) = xs := by
  simp [forest, emitFragment, build_emit]

-- Inside an element, or in a fragment, any forest preserves the open stack.
private theorem check_emit (xs : List Node) (es : List Event) (s : Shape)
    (h : s.phase = .fragment ∨ (s.phase = .after ∧ s.stack ≠ [])) :
    s.checkFrom (emitOnto xs es) = s.checkFrom es := by
  induction xs, es using emitOnto.induct generalizing s <;>
    rcases s with ⟨p, stack⟩ <;> cases p <;>
    simp_all [emitOnto, Shape.checkFrom, Shape.step, Except.bind]

theorem balanced_emit (xs : List Node) : Balanced (emitFragment xs) := by
  simp [Balanced, check, emitFragment, check_emit, Shape.checkFrom, Shape.finish]

-- Reify the prefix held by the builder, including all still-open start tags.
private def past : List (Tag × List Node) → List Event → List Event
  | [], es => es
  | (t, prev) :: ps, es => past ps (emitOnto prev.reverse (.start t :: es))

private theorem replay (es : List Event) (p : Phase) (b : Builder)
    (h : Shape.checkFrom ⟨p, b.parents.map (·.1.key)⟩ es = .ok ()) :
    emitFragment (es.foldl Builder.step b).rev.reverse =
      past b.parents (emitOnto b.rev.reverse es) := by
  induction es generalizing p b with
  | nil =>
    rcases b with ⟨_ | ⟨x, xs⟩, rev⟩
    · rfl
    · simp [Shape.checkFrom, Shape.finish] at h
  | cons e es ih =>
    rw [List.foldl_cons]
    rcases b with ⟨ps, rev⟩
    cases e with
    | start t =>
      simp only [Shape.checkFrom, Shape.step] at h
      split at h
      · cases h
      · rw [ih (if p = .before then .after else p)] <;> try exact h
        simp [Builder.step, past, emitOnto]
    | leaf l =>
      simp only [Shape.checkFrom, Shape.step] at h
      split at h
      · rw [ih p] <;> try exact h
        cases l <;> simp [Builder.step, emitOnto_append, Leaf.node, emitOnto]
      · cases h
    | stop k =>
      cases ps with
      | nil => cases h
      | cons x ps =>
        rcases x with ⟨⟨⟨q, n⟩, ns, attrs⟩, prev⟩
        simp only [Shape.checkFrom, Shape.step, List.map_cons] at h
        split at h
        · subst k
          rw [ih p] <;> try exact h
          simp [Builder.step, emitOnto_append, Tag.element, emitOnto, past]
        · cases h

theorem emit_forest {p : Phase} {es : List Event} (h : check p es = .ok ()) :
    emitFragment (forest es) = es := by
  simpa [forest, past, emitOnto] using replay es p {} h

private theorem check_after (xs : List Node) :
    check .after (emitFragment xs) = .ok () ↔ xs.all isMisc := by
  unfold check emitFragment
  induction xs with
  | nil => simp [emitOnto, Shape.checkFrom, Shape.finish]
  | cons x xs ih =>
    cases x <;> try {simp [emitOnto, Shape.checkFrom, Shape.step, Except.bind, isMisc, Leaf.node, ih]}
    next e => cases e; simp [emitOnto, Shape.checkFrom, Shape.step, Except.bind, isMisc]

private theorem check_root (e : Element) (xs : List Node) :
    check .before (emitFragment (.element e :: xs)) = check .after (emitFragment xs) := by
  cases e
  simp [check, emitFragment, emitOnto, Shape.checkFrom, Shape.step, Except.bind, check_emit]

private theorem misc_prefix (xs : List Node) (es : List Event) (h : xs.all isMisc) :
    check .before (emitOnto xs es) = check .before es := by
  induction xs with
  | nil => simp [emitOnto]
  | cons x xs ih =>
    cases x <;> simp_all [isMisc, emitOnto, check, Shape.checkFrom, Shape.step, Leaf.node, Except.bind]

theorem wellFormed_emit {d : Document} (h : Supported d) : WellFormed (emit d) := by
  unfold WellFormed emit
  rw [misc_prefix _ _ h.1, check_root, check_after]
  exact h.2

private theorem split_misc (s : Stream) (pre xs : List Node) (e : Element) (ys : List Node)
    (h : xs.all isMisc) :
    splitRoot s pre (xs ++ .element e :: ys) = ⟨s.xmlDecl, s.doctype, pre.reverse ++ xs, e, ys⟩ := by
  induction xs generalizing pre with
  | nil => simp [splitRoot]
  | cons x xs ih => cases x <;> simp_all [isMisc, splitRoot]

theorem split_emit {d : Document} (h : Supported d) :
    splitRoot (emit d) [] (forest (emit d).events) = d := by
  have he : (emit d).events = emitFragment (d.prolog ++ .element d.root :: d.epilog) := by
    simp [emit, emitFragment, emitOnto_append]
  rw [he, forest_emit, split_misc _ _ _ _ _ h.1]
  rfl

private theorem layout (xs : List Node) (h : check .before (emitFragment xs) = .ok ()) :
    ∃ pre e post, pre.all isMisc ∧ post.all isMisc ∧ xs = pre ++ .element e :: post := by
  induction xs with
  | nil => simp [check, emitFragment, emitOnto, Shape.checkFrom, Shape.finish] at h
  | cons x xs ih =>
    cases x with
    | element e =>
      rw [check_root, check_after] at h
      exact ⟨[], e, xs, rfl, h, rfl⟩
    | text _ | cdata _ =>
      simp [check, emitFragment, emitOnto, Shape.checkFrom, Shape.step, Except.bind, isMisc, Leaf.node] at h
    | comment _ | pi _ _ =>
      simp [check, emitFragment, emitOnto, Shape.checkFrom, Shape.step, Except.bind, isMisc, Leaf.node] at h
      obtain ⟨pre, e, post, hp, hq, rfl⟩ := ih h
      exact ⟨_ :: pre, e, post, by simpa only [List.all_cons, isMisc, Bool.true_and] using hp, hq, rfl⟩

theorem split_spec {s : Stream} (h : WellFormed s) :
    let d := splitRoot s [] (forest s.events)
    Supported d ∧ emit d = s := by
  have he := emit_forest h
  obtain ⟨pre, e, post, hp, hq, hs⟩ := layout (forest s.events) (by rw [he]; exact h)
  rw [hs, split_misc _ _ _ _ _ hp]
  refine ⟨⟨hp, hq⟩, ?_⟩
  rw [hs, emitFragment, emitOnto_append] at he
  simp [emit, emitFragment, he]

end Silmaril.Proofs.Formats.Xml.Sax
