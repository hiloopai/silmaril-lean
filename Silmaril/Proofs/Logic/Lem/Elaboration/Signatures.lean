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

private theorem lookup_filter {x y : String} (h : x ≠ y) (es : List (String × Signature)) :
    (es.filter fun p => p.1 != y).lookup x = es.lookup x := by
  induction es with
  | nil => rfl
  | cons p _ ih =>
    obtain ⟨z, b⟩ := p
    by_cases e : z = y <;> simp [e, beq_false_of_ne h, List.lookup_cons, ih]

private theorem pending_step {d : Surface.DeclNode} (step : Action t s d u jobs)
    (closed : s.adapted = false) (h : s.pending.lookup x = some sig) :
    (∃ ns e, Job.definition (s.key x) ns (some sig) e ∈ jobs) ∨
      (u.path = s.path ∧ u.pending.lookup x = some sig) := by
  cases step with
  | install h | scopedSpec h => cases closed.symm.trans h
  | inactive _ _ _ =>
    right
    obtain ⟨p, q⟩ := unchanged Scope.reserve (fun _ _ => ⟨rfl, rfl⟩) _ s
    exact ⟨p, q ▸ h⟩
  | inactiveClaim | claim | alias => exact .inr ⟨rfl, h⟩
  | @modules a _ ms _ =>
    right
    have g := unchanged Scope.publish (fun _ _ => ⟨rfl, rfl⟩) ms s
    cases a <;> first | exact ⟨rfl, h⟩ | exact ⟨g.1, g.2 ▸ h⟩
  | @spec n _ _ _ fresh _ _ =>
    right
    have ne : x ≠ n.val := by
      intro e
      simp [Scope.available, ← e, h] at fresh
    exact ⟨rfl, by simpa [Scope.specify, List.lookup_cons, beq_false_of_ne ne] using h⟩
  | @value _ _ n e _ _ _ _ =>
    by_cases eq : x = n.val
    · subst x
      exact .inl ⟨s.visible, e, by simp [h]⟩
    · exact .inr ⟨rfl, (lookup_filter eq _).trans h⟩

theorem discharge (block : Layout t s ds u jobs) (closed : s.adapted = false) (h : s.pending.lookup x = some sig) :
    ∃ ns e, Job.definition (s.key x) ns (some sig) e ∈ jobs := by
  induction block with
  | done g => rw [g] at h; cases h
  | step hd _ ih =>
    rcases pending_step hd closed h with ⟨ns, e, mem⟩ | ⟨path, h'⟩
    · exact ⟨ns, e, List.mem_append_left _ mem⟩
    · obtain ⟨ns, e, mem⟩ := ih ((mode_step hd).trans closed) h'
      simp only [Scope.key, path] at mem
      exact ⟨ns, e, List.mem_append_right _ mem⟩
  | nest _ _ _ _ ih =>
    obtain ⟨ns, e, mem⟩ := ih closed h
    exact ⟨ns, e, List.mem_append_right _ mem⟩

theorem specified {span n ascii ty}
    (block : Layout t s (⟨span, .spec n ascii ty⟩ :: ds) u jobs) (closed : s.adapted = false) :
    ∃ sig ns e, Specifies ty sig ∧ Job.definition (s.key n.val) ns (some sig) e ∈ jobs := by
  cases block with
  | step hd hr =>
    cases hd with
    | install h | scopedSpec h => cases closed.symm.trans h
    | inactive h => cases h
    | @spec _ _ _ sig _ _ g =>
      obtain ⟨ns, e, mem⟩ := discharge hr closed (x := n.val) (sig := sig) List.lookup_cons_self
      exact ⟨sig, ns, e, g, mem⟩

end Silmaril.Logic.Lem.Elaboration.Proofs
