module

public import Silmaril.Proofs.Logic.Lem.Elaboration.Unavailable

/-! Trace canonical type-only entries through scopes and file boundaries. -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Proofs
open Unavailable

variable {k : Key} {sig : Signature} {js xs ys : List Job}
variable {s u : Scope} {t : Surface.Target} {p : Publication}

private theorem widen (h : Issued xs k sig) (sub : xs ⊆ ys) : Issued ys k sig := by
  cases h with
  | plain valid mem => exact .plain valid (sub mem)
  | qualified preds valid mem => exact .qualified preds valid (sub mem)

-- Keep even hidden members. A later module alias or include can
-- republish one of them without introducing a new signature.
private inductive Has (k : Key) (sig : Signature) : Namespace → Prop where
  | here {e} : (k, sig) ∈ e.symbols.unavailable → Has k sig e
  | child {e x m} : (x, m) ∈ e.modules → Has k sig m → Has k sig e

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {es : List (α × β)} {x b}
    (h : es.lookup x = some b) : (x, b) ∈ es := by
  obtain ⟨_, _, eq, _⟩ := List.lookup_eq_some_iff.mp h
  rw [eq]; simp

private theorem has_lookup {ns : Namespace} (h : ns.unavailableAt k = some sig) : Has k sig ns := by
  unfold Namespace.unavailableAt at h
  cases g : ns.symbols.unavailable.lookup k with
  | some v =>
    simp [g] at h
    subst v
    exact .here (lookup_mem g)
  | none =>
    simp [g] at h
    obtain ⟨l, ⟨x, m⟩, r, eq, found, _⟩ := List.findSome?_eq_some_iff.mp h
    exact .child (x := x) (m := m) (by rw [eq]; simp) (.here (lookup_mem found))

private theorem has_module {ns m path} (h : Namespace.ContainsModule ns path m)
    (hm : Has k sig m) : Has k sig ns := by
  induction h with
  | here => exact hm
  | child g _ ih => exact .child (lookup_mem g) (ih hm)

private theorem has_overlay {e m : Namespace} (h : Has k sig (e.overlay m)) :
    Has k sig e ∨ Has k sig m := by
  cases h with
  | here g =>
    rcases List.mem_append.mp g with hm | he
    · exact .inr (.here hm)
    · exact .inl (.here he)
  | child g h =>
    rcases List.mem_append.mp g with hm | he
    · exact .inr (.child hm h)
    · exact .inl (.child he h)

private theorem has_table {id vs syms} (h : Has k sig (.table id vs [] syms)) :
    (k, sig) ∈ syms.unavailable := by
  cases h with
  | here g => exact g
  | child g _ => cases g

private def InScope (k : Key) (sig : Signature) (s : Scope) := Has k sig s.visible ∨ Has k sig s.exports

private theorem has_publish {e} (h : InScope k sig (s.publish e)) : InScope k sig s ∨ Has k sig e := by
  rcases h with h | h
  · exact (has_overlay h).imp_left Or.inl
  · exact (has_overlay h).imp_left Or.inr

private theorem names_only {id vs syms} (no : syms.unavailable = [])
    (h : InScope k sig (s.publish (.table id vs [] syms))) : InScope k sig s :=
  (has_publish h).resolve_right (fun g => by have := has_table g; simp [no] at this)

private theorem put_module {x e} (h : InScope k sig (s.putModule x e)) : InScope k sig s ∨ Has k sig e := by
  rcases has_publish h with h | h
  · exact .inl h
  right
  cases h with
  | here g => exact .here g
  | child g inner => cases List.mem_singleton.mp g; exact inner

private theorem module_group {e ps ms m} (g : ModuleGroup e ps ms) (hm : m ∈ ms)
    (h : Has k sig m) : Has k sig e := by
  induction g with
  | nil => cases hm
  | cons hp _ ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact has_module hp h
    · exact ih hm

private theorem fold_sources {α β : Type} {P : α → Prop} {Q : β → Prop} {f : α → β → α}
    (step : ∀ a b, P (f a b) → P a ∨ Q b) {bs : List β} {a : α} (h : P (bs.foldl f a)) :
    P a ∨ ∃ b ∈ bs, Q b := by
  induction bs generalizing a with
  | nil => exact .inl h
  | cons b _ ih =>
    rcases ih h with h | ⟨c, hc, g⟩
    · exact (step _ b h).imp_right fun g => ⟨b, List.mem_cons_self .., g⟩
    · exact .inr ⟨c, List.mem_cons_of_mem _ hc, g⟩

private theorem use_modules {a ps ms} (g : ModuleGroup s.visible ps ms)
    (h : InScope k sig (s.useModules a ms)) : InScope k sig s := by
  cases a with
  | importOnly => exact h
  | openOnly | openImport =>
    rcases h with h | h
    · change Has k sig (ms.foldl Namespace.overlay s.visible) at h
      rcases fold_sources (f := Namespace.overlay) (fun _ _ => has_overlay) h with h | ⟨m, hm, h⟩
      · exact .inl h
      · exact .inl (module_group g hm h)
    · exact .inr h
  | includeOnly | includeImport =>
    change InScope k sig (ms.foldl Scope.publish s) at h
    rcases fold_sources (f := Scope.publish) (fun _ _ => has_publish) h with h | ⟨m, hm, h⟩
    · exact h
    · exact .inl (module_group g hm h)

private theorem installation {span node}
    (check : required p node → Effect t s node p)
    (h : InScope k sig (s.install p node)) :
    InScope k sig s ∨ Issued [Job.install s ⟨span, node⟩ p] k sig := by
  by_cases needed : required p node
  · cases check needed with
    | spec valid =>
      rcases has_publish (s := s) h with old | g
      · exact .inl old
      have eq := List.mem_singleton.mp (has_table g)
      cases eq
      exact .inr (.plain valid (List.mem_cons_self ..))
    | qualified preds valid =>
      rcases has_publish (s := s) h with old | g
      · exact .inl old
      have eq := List.mem_singleton.mp (has_table g)
      cases eq
      exact .inr (.qualified preds valid (List.mem_cons_self ..))
    | confirm => exact .inl (names_only rfl h)
    | «alias» _ _ _ found _ =>
      rcases has_publish (s := s) h with old | g
      · exact .inl old
      have mem := has_table g
      simp [aliasPub, found] at mem
      obtain ⟨rfl, rfl⟩ := mem
      exact .inl (.inl (has_lookup found))
  · have none : p.qualifiedUnavailable = none ∧ p.unavailable = none ∧ p.unavailableAliases = [] := by
      simp [required] at needed
      grind
    left
    cases hp : p.pending with
    | none =>
      simp only [Scope.install, hp, none.1, none.2.1, none.2.2] at h
      exact names_only rfl h
    | some item =>
      obtain ⟨_, _, _⟩ := item
      simp only [Scope.install, hp, none.1, none.2.1, none.2.2, Scope.specify] at h
      exact names_only rfl (names_only rfl h)

private theorem reserve_list (es : List String) (h : InScope k sig (es.foldl Scope.reserve s)) :
    InScope k sig s := by
  induction es generalizing s with
  | nil => exact h
  | cons x _ ih => exact names_only rfl (ih (s := s.reserve x) h)

private theorem step {node} (a : Action t s node u js) (h : InScope k sig u) :
    InScope k sig s ∨ Issued js k sig := by
  cases a with
  | install _ _ _ _ _ check => exact installation check h
  | spec | scopedSpec | value => exact .inl (names_only rfl h)
  | claim | inactiveClaim => exact .inl h
  | @inactive _ xs =>
    left
    apply reserve_list xs
    cases node <;> first | exact h | exact names_only rfl h
  | modules g => exact .inl (use_modules g h)
  | «alias» _ hm =>
    rcases put_module h with hs | hs
    · exact .inl hs
    · exact .inl (.inl (has_module hm hs))

private def Earlier (k : Key) (sig : Signature) (prior js : List Job) : Prop :=
  ∀ pre sc d p post, js = pre ++ Job.install sc d p :: post →
    InScope k sig sc → Issued (prior ++ pre) k sig

private theorem earlier_append {prior}
    (a : Earlier k sig prior xs) (b : Earlier k sig (prior ++ xs) ys) :
    Earlier k sig prior (xs ++ ys) := by
  intro pre sc d p post eq h
  rcases List.append_eq_append_iff.mp eq with ⟨mid, heq, eys⟩ | ⟨mid, eq, rest⟩
  · simpa only [heq, List.append_assoc] using b _ _ _ _ _ eys h
  · cases mid with
    | nil =>
      simp at eq
      subst xs
      simpa using b [] _ _ _ _ rest.symm h
    | cons j more =>
      cases (List.cons.inj rest).1
      exact a _ _ _ _ _ eq h

private theorem earlier_step {prior node} (a : Action t s node u js)
    (start : InScope k sig s → Issued prior k sig) : Earlier k sig prior js := by
  intro pre sc d p post eq h
  have mem : Job.install sc d p ∈ js := by rw [eq]; simp
  cases a with
  | install =>
    cases List.mem_singleton.mp mem
    exact widen (start h) (fun _ m => List.mem_append_left _ m)
  | value | claim => cases List.mem_singleton.mp mem
  | _ => cases mem

private theorem block {ds prior} (a : Layout t s ds u js) (start : InScope k sig s → Issued prior k sig) :
    (InScope k sig u → Issued (prior ++ js) k sig) ∧ Earlier k sig prior js := by
  induction a generalizing prior with
  | done => simpa [Earlier] using start
  | @step s _ _ mid _ xs ys act _ ih =>
    have next (h : InScope k sig mid) : Issued (prior ++ xs) k sig := by
      rcases step act h with h | h
      · exact widen (start h) (fun _ m => List.mem_append_left _ m)
      · exact widen h (fun _ m => List.mem_append_right _ m)
    obtain ⟨last, late⟩ := ih next
    exact ⟨by simpa only [List.append_assoc] using last, earlier_append (earlier_step act start) late⟩
  | @nest s _ x body _ inner _ xs ys _ _ _ ib ir =>
    have enter (h : InScope k sig (s.enter x.val body)) : Issued prior k sig := by
      rcases h with h | h
      · exact start (.inl h)
      · cases has_table h
    obtain ⟨child, early⟩ := ib enter
    have leave (h : InScope k sig (s.leave x.val inner)) : Issued (prior ++ xs) k sig := by
      rcases put_module h with h | h
      · exact widen (start h) (fun _ m => List.mem_append_left _ m)
      · exact child (.inr h)
    obtain ⟨last, late⟩ := ir leave
    exact ⟨by simpa only [List.append_assoc] using last, earlier_append early late⟩

variable {reg out : Registry} {fs : List Surface.File} {w v : World}

private def FromJobs (k : Key) (sig : Signature) (js : List Job) (reg : Registry) : Prop :=
  ∀ m ∈ reg, Has k sig m.2.exports → Issued js k sig

private theorem imports {f n} (g : FromJobs k sig js reg)
    (h : InScope k sig (fileScope reg w f n)) : Issued js k sig := by
  rcases h with h | h
  · cases h with
    | here mem => cases mem
    | child mem h =>
      obtain ⟨m, hm, eq⟩ := ((visible_files (name := n)).mp mem).1
      exact g _ hm (eq.symm ▸ h)
  · cases has_table h

private theorem files {prior} (f : Files t reg w fs out v) (start : FromJobs k sig prior reg) :
    FromJobs k sig (prior ++ f.jobs) out ∧ Earlier k sig prior f.jobs := by
  induction f generalizing prior with
  | nil => simpa [Earlier, Files.jobs] using start
  | cons a rest ih =>
    obtain ⟨finish, early⟩ := block a.layout (imports start)
    have next : FromJobs k sig (prior ++ a.jobs) a.register := by
      intro m hm h
      rcases List.mem_cons.mp hm with rfl | hm
      · exact finish (.inr h)
      · exact widen (start m hm h) (fun _ g => List.mem_append_left _ g)
    obtain ⟨last, late⟩ := ih next
    exact ⟨by simpa only [Files.jobs, List.append_assoc] using last, earlier_append early late⟩

theorem unavailable_iff (b : Build t [] w fs) :
    (k, sig) ∈ b.exports.unavailable ↔ Issued b.files.jobs k sig := by
  constructor
  · intro h
    obtain ⟨m, hm, here⟩ := List.mem_flatMap.mp h
    exact (files (prior := []) b.files (by simp [FromJobs])).1 m hm (.here here)
  · intro h
    cases h with
    | plain _ job =>
      obtain ⟨_, _, _, _, _, _, mem⟩ := unavailable_spec b job rfl
      exact mem
    | qualified _ _ job =>
      obtain ⟨_, _, _, _, _, _, _, mem⟩ := qualified_unavailable b job rfl
      exact mem

theorem unavailable_before (b : Build t [] w fs) {pre d post}
    (eq : b.files.jobs = pre ++ Job.install s d p :: post)
    (found : s.visible.unavailableAt k = some sig) : Issued pre k sig :=
  (files (prior := []) b.files (by simp [FromJobs])).2 _ _ _ _ _ eq (.inl (has_lookup found))

theorem public_unavailable (b : Build t [] w fs) {path ns}
    (scope : (publicNames b.exports).ContainsModule path ns)
    (found : ns.unavailableAt k = some sig) : Issued b.files.jobs k sig := by
  cases has_module scope (has_lookup found) with
  | here g => cases g
  | child g h =>
    obtain ⟨m, hm, eq⟩ := List.mem_map.mp g
    cases eq
    exact (files (prior := []) b.files (by simp [FromJobs])).1 m hm h

end Silmaril.Logic.Lem.Elaboration.Proofs
