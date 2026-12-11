module

public import Silmaril.Logic.Lem.Elaboration.Layout.Defs

/-! A pending signature survives every step except its own definition. -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Proofs

variable {t : Surface.Target} {s u : Scope} {ds : List Surface.Decl} {jobs : List Job}
variable {x : String} {sig : Signature}

private theorem unchanged {α : Type} (op : Scope → α → Scope)
    (h : ∀ s a, (op s a).path = s.path ∧ (op s a).pending = s.pending)
    (xs : List α) (s : Scope) :
    (xs.foldl op s).path = s.path ∧ (xs.foldl op s).pending = s.pending := by
  induction xs generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons a _ ih => exact ⟨(ih _).1.trans (h s a).1, (ih _).2.trans (h s a).2⟩

theorem path_step {d : Surface.DeclNode} (step : Action t s d u jobs) : u.path = s.path := by
  cases step with
  | inactive => exact (unchanged Scope.reserve (fun _ _ => ⟨rfl, rfl⟩) _ s).1
  | @modules a _ ms _ =>
    cases a <;> first | rfl | exact (unchanged Scope.publish (fun _ _ => ⟨rfl, rfl⟩) ms s).1
  | _ => rfl

private theorem fold_mode {α : Type} (op : Scope → α → Scope)
    (h : ∀ s a, (op s a).adapted = s.adapted) (xs : List α) (s : Scope) :
    (xs.foldl op s).adapted = s.adapted := by
  induction xs generalizing s with
  | nil => rfl
  | cons a _ ih => exact (ih _).trans (h s a)

theorem mode_step {d : Surface.DeclNode} (step : Action t s d u jobs) : u.adapted = s.adapted := by
  cases step with
  | inactive => exact fold_mode Scope.reserve (fun _ _ => rfl) _ s
  | @modules a _ ms _ =>
    cases a <;> first | rfl | exact fold_mode Scope.publish (fun _ _ => rfl) ms s
  | _ => rfl

theorem lookup_filter {β : Type} (keep : String → Bool) (hx : keep x = true)
    (es : List (String × β)) :
    (es.filter fun e => keep e.1).lookup x = es.lookup x := by
  induction es with
  | nil => rfl
  | cons p _ ih =>
    obtain ⟨z, b⟩ := p
    by_cases e : x = z
    · subst z; simp [hx]
    · cases h : keep z <;> simp [h, beq_false_of_ne e, List.lookup_cons, ih]

private theorem survives {p : Publication} {d : Surface.DeclNode}
    (valid : p.valid s = true) (hx : x ∉ p.values) (h : s.pending.lookup x = some sig) :
    (s.install p d).pending.lookup x = some sig := by
  have old := (lookup_filter (fun y => !p.values.contains y) (by simp [hx]) _).trans h
  cases hp : p.pending with
  | none => simpa only [Scope.install, hp] using old
  | some item =>
    obtain ⟨y, ascii, ty⟩ := item
    have ne : x ≠ y := by
      intro eq
      subst y
      simp [Publication.valid, hp, Scope.available, h] at valid
    simpa [Scope.install, hp, Scope.specify, List.lookup_cons, beq_false_of_ne ne] using old

@[expose] def Discharges (mode : Bool) (jobs : List Job) (k : Key) (sig : Signature) : Prop :=
  (∃ ns e, Job.definition k ns (some sig) e ∈ jobs) ∨
  (mode = true ∧ ∃ s d p x, Job.install s d p ∈ jobs ∧ x ∈ p.values ∧
    s.key x = k ∧ s.pending.lookup x = some sig)

theorem Discharges.widen {mode k xs} (h : Discharges mode xs k sig) (sub : xs ⊆ jobs) :
    Discharges mode jobs k sig := by
  rcases h with ⟨ns, e, hx⟩ | ⟨en, s, d, p, x, hx, g⟩
  · exact .inl ⟨ns, e, sub hx⟩
  · exact .inr ⟨en, s, d, p, x, sub hx, g⟩

private theorem pending_step {d : Surface.DeclNode} (step : Action t s d u jobs)
    (h : s.pending.lookup x = some sig) :
    Discharges s.adapted jobs (s.key x) sig ∨ u.pending.lookup x = some sig := by
  cases step with
  | @install _ span p enabled _ _ valid =>
    by_cases hx : x ∈ p.values
    · exact .inl (.inr ⟨enabled, s, _, p, x, List.mem_cons_self .., hx, rfl, h⟩)
    · exact .inr (survives valid hx h)
  | inactive => exact .inr ((unchanged Scope.reserve (fun _ _ => ⟨rfl, rfl⟩) _ s).2 ▸ h)
  | inactiveClaim | claim | alias => exact .inr h
  | @modules a _ ms _ =>
    right
    have g := unchanged Scope.publish (fun _ _ => ⟨rfl, rfl⟩) ms s
    cases a <;> first | exact h | exact g.2 ▸ h
  | @spec n _ _ _ fresh _ _ | @scopedSpec n _ _ _ _ fresh _ _ =>
    right
    have ne : x ≠ n.val := by
      intro e
      simp [Scope.available, ← e, h] at fresh
    simpa [Scope.specify, List.lookup_cons, beq_false_of_ne ne] using h
  | @value _ _ n e _ _ _ _ =>
    by_cases eq : x = n.val
    · subst x
      exact .inl (.inl ⟨s.visible, e, by simp [h]⟩)
    · exact .inr ((lookup_filter (· != n.val) (by simp [eq]) _).trans h)

theorem discharge (block : Layout t s ds u jobs) (h : s.pending.lookup x = some sig) :
    Discharges s.adapted jobs (s.key x) sig := by
  induction block with
  | done g => rw [g] at h; cases h
  | step hd _ ih =>
    rcases pending_step hd h with mem | h'
    · exact mem.widen (fun _ m => List.mem_append_left _ m)
    · have g := ih h'
      simp only [Scope.key, path_step hd, mode_step hd] at g
      exact g.widen (fun _ m => List.mem_append_right _ m)
  | nest _ _ _ _ ih => exact (ih h).widen (fun _ m => List.mem_append_right _ m)

/-- Locate the remainder of the lexical block after an installation. -/
theorem after_install {sc d p} (block : Layout t s ds u jobs) (job : Job.install sc d p ∈ jobs) :
    Action t sc d.val (sc.install p d.val) [.install sc d p] ∧
      ∃ rest out js, Layout t (sc.install p d.val) rest out js ∧ js ⊆ jobs := by
  induction block with
  | done => cases job
  | @step _ decl _ _ _ _ _ hd hr ih =>
    rcases List.mem_append.mp job with m | m
    · obtain ⟨span, node⟩ := decl
      cases hd with
      | install en on ext valid spec check site =>
        cases List.mem_singleton.mp m
        exact ⟨.install en on ext valid spec check site, _, _, _, hr, fun _ h => List.mem_append_right _ h⟩
      | value | claim => cases List.mem_singleton.mp m
      | _ => cases m
    · obtain ⟨a, _, _, _, b, sub⟩ := ih m
      exact ⟨a, _, _, _, b, fun _ h => List.mem_append_right _ (sub h)⟩
  | nest _ _ _ ib ir =>
    rcases List.mem_append.mp job with m | m
    · obtain ⟨a, _, _, _, b, sub⟩ := ib m
      exact ⟨a, _, _, _, b, fun _ h => List.mem_append_left _ (sub h)⟩
    · obtain ⟨a, _, _, _, b, sub⟩ := ir m
      exact ⟨a, _, _, _, b, fun _ h => List.mem_append_right _ (sub h)⟩

private theorem unchanged_families {α : Type} (op : Scope → α → Scope)
    (h : ∀ s a, (op s a).pendingFamilies = s.pendingFamilies) (xs : List α) (s : Scope) :
    (xs.foldl op s).pendingFamilies = s.pendingFamilies := by
  induction xs generalizing s with
  | nil => rfl
  | cons a _ ih => exact (ih _).trans (h s a)

private theorem pending_family_step {sig : Numeric.Source.Signature} {d : Surface.DeclNode}
    (step : Action t s d u jobs) (h : s.pendingFamilies.lookup x = some sig) :
    (∃ span p, Job.install s ⟨span, d⟩ p ∈ jobs ∧ x ∈ p.families) ∨
      u.pendingFamilies.lookup x = some sig := by
  cases step with
  | @install _ span p _ _ _ valid =>
    by_cases hx : x ∈ p.families
    · exact .inl ⟨_, _, List.mem_cons_self .., hx⟩
    right
    have old := (lookup_filter (fun y => !p.families.contains y) (by simp [hx]) _).trans h
    cases hp : p.pendingFamily with
    | none => simpa [Scope.install, hp] using old
    | some item =>
      obtain ⟨y, ascii, ty⟩ := item
      have ne : x ≠ y := by
        intro eq
        subst y
        simp [Publication.valid, hp, Scope.available, h] at valid
      simpa [Scope.install, hp, List.lookup_cons, beq_false_of_ne ne] using old
  | inactive => exact .inr (unchanged_families Scope.reserve (fun _ _ => rfl) _ s ▸ h)
  | @modules a _ ms _ =>
    right
    have g := unchanged_families Scope.publish (fun _ _ => rfl) ms s
    cases a <;> first | exact h | exact g ▸ h
  | _ => exact .inr h

theorem discharge_family {sig : Numeric.Source.Signature} (block : Layout t s ds u jobs)
    (h : s.pendingFamilies.lookup x = some sig) :
    ∃ sc d p, Job.install sc d p ∈ jobs ∧ x ∈ p.families ∧
      sc.path = s.path ∧ sc.pendingFamilies.lookup x = some sig := by
  induction block with
  | done _ g => rw [g] at h; cases h
  | step hd _ ih =>
    rcases pending_family_step hd h with ⟨_, _, m, hx⟩ | h'
    · exact ⟨_, _, _, List.mem_append_left _ m, hx, rfl, h⟩
    · obtain ⟨_, _, _, m, hx, path, g⟩ := ih h'
      exact ⟨_, _, _, List.mem_append_right _ m, hx, path.trans (path_step hd), g⟩
  | nest _ _ _ _ ih =>
    obtain ⟨_, _, _, m, hx, path, g⟩ := ih h
    exact ⟨_, _, _, List.mem_append_right _ m, hx, path, g⟩

theorem specified {span n ascii ty}
    (block : Layout t s (⟨span, .spec n ascii ty⟩ :: ds) u jobs) (closed : s.adapted = false) :
    ∃ sig ns e, Specifies ty sig ∧ Job.definition (s.key n.val) ns (some sig) e ∈ jobs := by
  cases block with
  | step hd hr =>
    cases hd with
    | install h | scopedSpec h => cases closed.symm.trans h
    | inactive h => cases h
    | @spec _ _ _ sig _ _ g =>
      rcases discharge hr (x := n.val) (sig := sig) List.lookup_cons_self with ⟨ns, e, mem⟩ | ⟨en, _⟩
      · exact ⟨sig, ns, e, g, mem⟩
      · cases closed.symm.trans en

end Silmaril.Logic.Lem.Elaboration.Proofs
