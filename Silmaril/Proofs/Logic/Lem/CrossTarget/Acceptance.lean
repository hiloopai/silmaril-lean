module

public import Silmaril.Logic.Lem.CrossTarget.Defs

namespace Silmaril.Logic.Lem.CrossTarget.Proofs
open Elaboration
variable {ss : Sources} {manual : Bool}

private theorem all_ok {α : Type} {P : α → Prop} {f : ∀ x, Check (PLift (P x))}
    (ok : ∀ x (h : P x), f x = .ok ⟨h⟩) (xs : List α) (h : ∀ x ∈ xs, P x) :
    checkAll f xs = .ok ⟨h⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.forall_mem_cons.mp h
    rw [checkAll, ok x hx, ih hs]
    rfl

private theorem separate_ok (a b : Site) (h : a.Separate b) : checkSeparate a b = .ok ⟨h⟩ := by
  unfold checkSeparate
  split <;> simp [*]

private theorem audit_ok {specs xs} (h : Audit manual specs xs) : audit manual specs xs = .ok ⟨h⟩ := by
  induction xs generalizing specs with
  | nil => rfl
  | cons s xs ih =>
    obtain ⟨cov, more⟩ := List.forall_mem_cons.mp h.named
    obtain ⟨sep, pair⟩ := List.pairwise_cons.mp h.separate
    have pre : manual → s.kind = .ordinary → s.tagged → s.key ∈ specs := fun m => (h.preceded m).1
    have tail : Audit manual (if s.kind = .spec then s.key :: specs else specs) xs :=
      ⟨more, pair, fun m => (h.preceded m).2⟩
    simp only [audit, all_ok (separate_ok s) xs sep, dite_eq_left cov, dite_eq_left pre, ih tail]
    rfl

private theorem compatible_ok (k l a b) (h : Compatible a b) :
    checkCompatible k l a b = .ok ⟨h⟩ := dite_eq_left h

private theorem typed_ok (s a b q f g) (h : Typed s a b q f g) : checkTyped s a b q f g = .ok ⟨h⟩ := by
  simp only [checkTyped, compatible_ok _ _ _ _ h.compatible, dite_eq_left h.known,
    dite_eq_left h.hol, dite_eq_left h.isa, dite_eq_left h.tuples]
  rfl

private theorem scope_ok (a b : Job) (h : position a = position b → sameScope (scopeOf a) (scopeOf b)) :
    checkScope a b = .ok ⟨h⟩ := by
  by_cases eq : position a = position b
  · simp [checkScope, eq, h eq]
  · exact dite_eq_left eq

public theorem availability_ok {t u r r' w v xs ys} {a : Build t r w xs} {b : Build u r' v ys}
    (h : Availability a b) : checkAvailability a b = .ok ⟨h⟩ := by
  unfold checkAvailability
  rw [dite_eq_left h.left, dite_eq_left h.right]
  rw [all_ok (fun _ ok => dite_eq_left ok) _ h.schemes]
  rfl

public theorem qualifications_ok {h : Spine .hol ss} {i : Spine .isabelle ss}
    (sites : List Site) (m : Spine.QualifiedMatch h i) : Spine.checkQualifications h i sites = .ok ⟨m⟩ := by
  unfold Spine.checkQualifications
  exact all_ok (fun _ ok => dite_eq_left ok) _ m

public theorem selections_ok {α : Type} {h : Spine .hol ss} {i : Spine .isabelle ss}
    (c : Spine.SelectionChecks h i manual) (test : Unit → Check α) {v} (pass : test () = .ok v) :
    Spine.checkSelections h i manual test = .ok ⟨v, c⟩ := by
  unfold Spine.checkSelections
  dsimp only
  simp only [availability_ok c.availability, dite_eq_left c.names]
  have src := audit_ok c.source
  unfold Spine.rows at src
  rw [src, pass, qualifications_ok _ c.qualified]
  have typ := all_ok (fun s => typed_ok s (profile (Spine.world h) s.key) (profile (Spine.world i) s.key)
    (((Spine.qualifications h).lookup s.key).map Qualification.plain) (fun _ => (Spine.groupedPair? h i s.key).isSome)
    (fun _ => (Unused.atRow? h i s).isSome)) _ c.typed
  unfold Spine.rows at typ
  simp only [typ, all_ok (f := checkOwner (Spine.aliases h i)) (fun _ ok => dite_eq_left ok) _ c.owners,
    all_ok (fun j => all_ok (fun k => compatible_ok k (location j) (profile (Spine.world h) k) (profile (Spine.world i) k))
      (published j)) _ c.installed,
    all_ok (fun j => all_ok (scope_ok j) (Spine.jobs i)) _ c.frozen, dite_eq_left c.publicScope]
  rfl

public theorem compare_ok {h : Standard.Linked .hol ss} {i : Standard.Linked .isabelle ss}
    (c : Consistent h i manual) : compare h i manual = .ok ⟨c⟩ := by
  have pass := all_ok (f := checkCoverage h i) (fun _ ok => dite_eq_left ok) _ c.coverage
  rw [compare, checkSelections, selections_ok c.toSelectionChecks _ pass]
  rfl

private theorem inspection_ok {h : Standard.Linked .hol ss} {i : Standard.Linked .isabelle ss}
    (c : SelectionChecks h i manual) : inspectCoverage h i manual = .ok ⟨coverageGaps h i, rfl, c⟩ := by
  let xs : {xs // xs = coverageGaps h i} := ⟨_, rfl⟩
  rw [inspectCoverage, checkSelections, selections_ok c (fun _ => .ok xs) rfl]
  rfl

public theorem link_ok {full? profile} {d : Linked ss manual}
    (h : Standard.linkSources .hol ss full? (profile := profile .hol) = .ok d.hol)
    (i : Standard.linkSources .isabelle ss full? (profile := profile .isabelle) = .ok d.isa) :
    linkSources ss manual full? profile = .ok d := by
  rw [CrossTarget.linkSources, h, i]
  simp only [Except.mapError, bind, Except.bind, compare_ok d.consistent]

public theorem check_iff {p : Prop} {e : Check (PLift p)} (accept : ∀ h : p, e = .ok ⟨h⟩) :
    e.isOk ↔ p := by
  cases e with
  | error d => exact ⟨(fun h => by cases h), fun h => by cases accept h⟩
  | ok h => exact ⟨fun _ => h.down, fun _ => rfl⟩

public theorem manual_iff {h : Standard.Linked .hol ss} {i : Standard.Linked .isabelle ss} :
    Consistent h i true ↔ Consistent h i false ∧ Preceded [] (rows h i) := by
  constructor
  · intro c
    exact ⟨{c with source := {c.source with preceded := fun _ => c.source.preceded rfl}},
      c.source.preceded rfl⟩
  · rintro ⟨c, pre⟩
    exact {c with source := {c.source with preceded := fun _ => pre}}

variable (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss)

public theorem inspectCoverage_iff (manual : Bool) :
    (inspectCoverage h i manual).isOk ↔ SelectionChecks h i manual := by
  constructor
  · intro ok
    cases a : inspectCoverage h i manual with
    | error e => rw [a] at ok; cases ok
    | ok x => exact x.property.2
  · intro ok
    rw [inspection_ok ok]
    rfl

private theorem coverage_eq_nil :
    coverageGaps h i = [] ↔ ∀ p ∈ declarations h.source.inputs, covered h i p := by
  simp [coverageGaps, List.filter_eq_nil_iff]

public theorem coverage_gap {path l node}
    (mem : (path, ⟨l, node⟩) ∈ coverageGaps h i) :
    active .hol node = false ∧ active .isabelle node = false := by
  have no := (List.mem_filter.mp mem).2
  unfold covered at no
  split at no <;> simp_all [active, Directives.valueSelected]

public theorem inspection_strict (manual : Bool) :
    (compare h i manual).isOk ↔ (inspectCoverage h i manual).isOk ∧ coverageGaps h i = [] := by
  rw [check_iff compare_ok, inspectCoverage_iff, coverage_eq_nil]
  exact ⟨fun x => ⟨x.toSelectionChecks, x.coverage⟩, fun y => ⟨y.1, y.2⟩⟩

end Silmaril.Logic.Lem.CrossTarget.Proofs
