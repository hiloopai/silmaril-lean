module

public import Silmaril.Proofs.Logic.Lem.Elaboration.Source

/-! Persistence of type-only exports and reflection of the final collision check. -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Proofs

variable {t : Surface.Target} {w v : World} {reg out : Registry} {fs : List Surface.File}
variable {k : Key} {sig : Signature}

theorem vacant_before (f : Extension w v) (h : v.vacant k) : w.lookup k = none ∧ w.familyAt k = none := by
  simp only [World.vacant, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  constructor
  · cases g : w.lookup k with
    | none => rfl
    | some c => cases h.1.symm.trans (lookup f k c g)
  · cases g : w.familyAt k with
    | none => rfl
    | some a => cases h.2.symm.trans (f.family g)

theorem separated_build {hooks fuel} {b : Build t reg w fs}
    (ok : buildWith t reg w hooks fuel fs = .ok b) : b.separated := by
  unfold buildWith at ok
  cases h : buildChain t reg w hooks fuel fs with
  | error => rw [h] at ok; cases ok
  | ok a =>
    rw [h] at ok
    simp only [bind, Except.bind] at ok
    by_cases g : a.separated
    · simp [g] at ok
      exact (Except.ok.inj ok) ▸ g
    · simp [g, reject] at ok

theorem separated_after {r D prev hooks} {a : DevelopmentWith r D prev} {b : DevelopmentWith r D (prev ++ fs)}
    (ok : linkAfter hooks a fs = .ok b) : b.separated := by
  unfold linkAfter at ok
  by_cases hv : !r.validTypes
  · erw [ite_eq_left hv] at ok; cases ok
  erw [ite_eq_right hv] at ok
  by_cases hb : r.target matches .hol | .isabelle | .ocaml | .coq | .lem
  · erw [ite_eq_left hb] at ok
    cases hv : validateAgainst a.exports fs with
    | error => rw [hv] at ok; cases ok
    | ok =>
      cases hb : buildWith r.target a.exports a.world (hooks.forward a.files.extension) fs.length fs with
      | error => rw [hv, hb] at ok; cases ok
      | ok next =>
        rw [hv, hb] at ok
        cases Except.ok.inj ok
        exact separated_build (b := next) hb
  · erw [ite_eq_right hb] at ok; cases ok

theorem separated_source {r D hooks ss} {b : SourceDevelopmentWith r D ss}
    (ok : linkSourcesWith r D hooks ss = .ok b) : b.development.separated := by
  unfold linkSourcesWith at ok
  split at ok
  · cases ok
  · rename_i fs _
    cases h : linkFilesWith r D hooks fs with
    | error => rw [h] at ok; cases ok
    | ok a =>
      rw [h] at ok
      cases Except.ok.inj ok
      exact separated_after h

variable {s u : Scope} {d : Surface.Decl} {p : Publication} {jobs : List Job}

theorem unavailable_effect (b : Build t reg w fs) (h : Job.install s d p ∈ b.files.jobs)
    (needed : Unavailable.required p d.val) : Unavailable.Effect t s d.val p := by
  obtain ⟨act, _⟩ := following_files b.files h
  cases d
  generalize s.install p _ = mid at act
  cases act with
  | install _ _ _ _ _ valid => exact valid needed

private abbrev Keeps (s u : Scope) := s.exports.symbols.unavailable ⊆ u.exports.symbols.unavailable

private theorem keeps_publish (s : Scope) (e : Namespace) : Keeps s (s.publish e) :=
  fun _ h => List.mem_append_right _ h

private theorem keeps_fold {α : Type} (f : Scope → α → Scope)
    (h : ∀ s a, Keeps s (f s a)) (xs : List α) (s : Scope) : Keeps s (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => exact fun _ g => g
  | cons a _ ih => exact fun _ g => ih _ (h s a g)

private theorem keeps_step {d} (a : Action t s d u jobs) : Keeps s u := by
  cases a with
  | @inactive d xs => cases d <;> exact keeps_fold Scope.reserve (fun _ _ => keeps_publish ..) xs s
  | @modules m _ ms _ =>
    cases m <;> first | exact fun _ g => g | exact keeps_fold _ keeps_publish ms s
  | @install _ _ p =>
    intro k hk
    cases h : p.pending with
    | none => simp only [Scope.install, h]; exact keeps_publish _ _ hk
    | some v =>
      obtain ⟨_, _, _⟩ := v
      simp only [Scope.install, h, Scope.specify]
      exact keeps_publish _ _ (keeps_publish _ _ hk)
  | _ => first | exact fun _ g => g | exact keeps_publish ..

private theorem keeps_block {ds} (h : Layout t s ds u jobs) : Keeps s u := by
  induction h with
  | done => exact fun _ g => g
  | step a _ ih => exact fun _ g => ih (keeps_step a g)
  | nest _ _ _ _ ih => exact fun _ g => ih (keeps_publish _ _ g)

private theorem block_export {ds sc} (h : Layout t s ds u jobs)
    (job : Job.install sc d p ∈ jobs) (mem : (k, sig) ∈ (sc.install p d.val).exports.symbols.unavailable) :
    (k, sig) ∈ u.exports.symbols.unavailable := by
  induction h with
  | done => cases job
  | @step _ decl _ _ _ _ _ a tail ih =>
    obtain ⟨span, node⟩ := decl
    rcases List.mem_append.mp job with h | h
    · cases a with
      | install => cases List.mem_singleton.mp h; exact keeps_block tail mem
      | value | claim => cases List.mem_singleton.mp h
      | _ => cases h
    · exact ih h
  | nest _ _ rest ib ir =>
    rcases List.mem_append.mp job with h | h
    · exact keeps_block rest (List.mem_append_left _ (ib h))
    · exact ir h

private theorem keeps_registry (f : Files t reg w fs out v) : reg.unavailable ⊆ out.unavailable := by
  induction f with
  | nil => exact fun _ h => h
  | cons a _ ih =>
    intro e he
    apply ih
    simp only [TypedFile.register, Registry.unavailable, List.flatMap_cons]
    exact List.mem_append_right _ he

theorem files_export (f : Files t reg w fs out v)
    (job : Job.install s d p ∈ f.jobs) (mem : (k, sig) ∈ (s.install p d.val).exports.symbols.unavailable) :
    (k, sig) ∈ out.unavailable := by
  induction f with
  | nil => cases job
  | cons a rest ih =>
    rcases List.mem_append.mp job with h | h
    · apply keeps_registry rest
      simp only [TypedFile.register, Registry.unavailable, List.flatMap_cons]
      exact List.mem_append_left _ (block_export a.layout h mem)
    · exact ih h

open Unavailable

theorem spec_names (s : Scope) (n : Surface.Name) (ascii : Option String) (ty : Surface.Scheme)
    (sig : Signature) (await : Bool) {y : String} (name : y ∈ n.val :: ascii.toList) :
    let out := s.install (specPub n.val ascii sig await) (.spec n ascii ty)
    out.visible.values.lookup y = some (s.key n.val) ∧ out.exports.values.lookup y = some (s.key n.val) ∧
    out.exports.symbols.sources.lookup (s.key n.val) = some (.spec n ascii ty) ∧
    out.exports.unavailableAt (s.key n.val) = some sig := by
  cases ascii <;> simp only [Option.toList, List.mem_cons, List.not_mem_nil, or_false] at name
  all_goals first | subst y | rcases name with rfl | rfl
  all_goals simp [Scope.install, specPub, Scope.publish, Namespace.overlay, Namespace.values,
    Namespace.unavailableAt, Namespace.symbols, List.lookup_cons, Publication.typeNames]
  split <;> rfl

theorem unavailable_spec (b : Build t reg w fs) {x ascii}
    (job : Job.install s d p ∈ b.files.jobs) (h : p.unavailable = some (x, ascii, sig)) :
    ∃ n ty, d.val = .spec n ascii ty ∧ n.val = x ∧ SpecifiesIn s.visible ty sig ∧
      p = specPub x ascii sig p.awaitUndefined ∧ (s.key x, sig) ∈ b.exports.unavailable := by
  obtain ⟨span, node⟩ := d
  have effect := unavailable_effect b job (by simp [required, h])
  cases effect with
  | spec typed =>
    cases Option.some.inj h
    refine ⟨_, _, rfl, rfl, typed, rfl, files_export b.files job ?_⟩
    simp [Scope.install, specPub, Scope.publish, Namespace.overlay, Namespace.symbols]
  | qualified | confirm | «alias» => cases h

theorem qualified_unavailable (b : Build t reg w fs) {x}
    (job : Job.install s d p ∈ b.files.jobs) (h : p.qualifiedUnavailable = some (x, sig)) :
    ∃ n ty, d.val = .spec n none ty ∧ n.val = x ∧ Classes.Source.predicates ty ≠ [] ∧
      SpecifiesIn s.visible (Classes.Source.withoutClasses ty) sig ∧
      p = qualifiedPub x sig ∧ (s.key x, sig) ∈ b.exports.unavailable := by
  obtain ⟨span, node⟩ := d
  have effect := unavailable_effect b job (by simp [required, h])
  cases effect with
  | qualified needs typed =>
    cases Option.some.inj h
    refine ⟨_, _, rfl, rfl, needs, typed, rfl, files_export b.files job ?_⟩
    simp [Scope.install, qualifiedPub, Scope.publish, Namespace.overlay, Namespace.symbols]
  | spec | confirm | «alias» => cases h

theorem unavailable_alias (b : Build t reg w fs) {name}
    (job : Job.install s d p ∈ b.files.jobs) (h : (name, k) ∈ p.unavailableAliases) :
    ∃ path sig, d.val = .directive (.asciiRep .all .function path name) ∧
      s.visible.unavailableAt k = some sig ∧
      (s.install p d.val).visible.values.lookup name = some k ∧
      (s.install p d.val).exports.values.lookup name = some k ∧
      (k, sig) ∈ b.exports.unavailable := by
  obtain ⟨span, node⟩ := d
  have nonempty : p.unavailableAliases ≠ [] := fun e => by rw [e] at h; cases h
  have effect := unavailable_effect b job (by simp [required, nonempty])
  cases effect with
  | spec | qualified | confirm => cases h
  | «alias» _ _ _ found _ =>
    cases List.mem_singleton.mp h
    refine ⟨_, _, rfl, found, ?_, ?_, files_export b.files job ?_⟩
    all_goals simp [Scope.install, aliasPub, Scope.publish, Namespace.overlay, Namespace.values, Namespace.symbols, found]

private theorem pending_fold {α : Type} (f : Scope → α → Scope)
    (h : ∀ s a, (f s a).pendingUndefined = s.pendingUndefined) (xs : List α) (s : Scope) :
    (xs.foldl f s).pendingUndefined = s.pendingUndefined := by
  induction xs generalizing s with
  | nil => rfl
  | cons a _ ih => exact (ih _).trans (h s a)

private theorem pending_unchanged {node}
    (step : Action t s node u jobs) (no : ∀ sc d p, Job.install sc d p ∉ jobs) :
    u.pendingUndefined = s.pendingUndefined := by
  cases step with
  | install => exact (no _ _ _ (List.mem_cons_self ..)).elim
  | inactive => exact pending_fold Scope.reserve (fun _ _ => rfl) _ s
  | @modules a _ ms _ =>
    cases a <;> first | rfl | exact pending_fold Scope.publish (fun _ _ => rfl) ms s
  | _ => rfl

private theorem remains {node x} (valid : p.valid s) (other : p.confirmsUndefined ≠ some x)
    (h : s.pendingUndefined.lookup x = some sig) :
    (s.install p node).pendingUndefined.lookup x = some sig := by
  have old := (lookup_filter (fun y => p.confirmsUndefined != some y) (by simp [other]) _).trans h
  cases hp : p.unavailable with
  | none => simpa [Scope.install, hp] using old
  | some entry =>
    obtain ⟨y, a, v⟩ := entry
    have ne : x ≠ y := by
      intro eq
      subst y
      simp [Publication.valid, hp, Scope.available, h] at valid
    cases ha : p.awaitUndefined <;> simpa [Scope.install, hp, ha, List.lookup_cons, beq_false_of_ne ne] using old

private theorem confirms {ds x} (h : Layout t s ds u jobs)
    (found : s.pendingUndefined.lookup x = some sig) :
    ∃ sc d p, Job.install sc d p ∈ jobs ∧ sc.path = s.path ∧
      p.confirmsUndefined = some x ∧ sc.pendingUndefined.lookup x = some sig := by
  induction h with
  | done _ _ g => rw [g] at found; cases found
  | @step s node _ mid _ xs ys a rest ih =>
    have forward (h : mid.pendingUndefined.lookup x = some sig) :
        ∃ sc d p, Job.install sc d p ∈ xs ++ ys ∧ sc.path = s.path ∧
          p.confirmsUndefined = some x ∧ sc.pendingUndefined.lookup x = some sig := by
      obtain ⟨sc, d, p, hj, path, g⟩ := ih h
      exact ⟨sc, d, p, List.mem_append_right _ hj, path.trans (path_step a), g⟩
    obtain ⟨span, node⟩ := node
    have saved := a
    cases a with
    | @install _ l p _ _ _ valid =>
      by_cases eq : p.confirmsUndefined = some x
      · exact ⟨s, ⟨l, node⟩, p, List.mem_append_left _ (List.mem_cons_self ..), rfl, eq, found⟩
      · exact forward (remains valid eq found)
    | _ => exact forward ((pending_unchanged saved (by simp)).symm ▸ found)
  | nest _ _ _ _ ih =>
    obtain ⟨sc, d, p, hj, path, g⟩ := ih found
    exact ⟨sc, d, p, List.mem_append_right _ hj, path, g⟩

theorem confirmed (b : Build t reg w fs) {x ascii}
    (job : Job.install s d p ∈ b.files.jobs) (h : p.unavailable = some (x, ascii, sig))
    (await : p.awaitUndefined) :
    ∃ sc : Scope, ∃ dst n xs, sc.path = s.path ∧ (dst == t) ∧
      InSources fs s.path (.directive (.termRep dst .function ⟨n, []⟩ xs .undefined)) ∧
      sc.visible.values.lookup n.val = some (s.key x) ∧ sc.pendingUndefined.lookup x = some sig ∧
      Directives.operandsOK .function (formals sig.result) xs .undefined := by
  obtain ⟨_, _, _, _, block, sub⟩ := following_files b.files job
  have waiting : (s.install p d.val).pendingUndefined.lookup x = some sig := by simp [Scope.install, h, await]
  obtain ⟨sc, ⟨l, node⟩, q, mem, path, key, ty⟩ := confirms block waiting
  change sc.path = s.path at path
  have src := (install_origin b (sub mem)).1
  have effect := unavailable_effect b (sub mem) (by simp [required, key])
  cases effect with
  | spec | qualified | «alias» => cases key
  | confirm on hk hp ok =>
    cases Option.some.inj key
    cases Option.some.inj (ty.symm.trans hp)
    exact ⟨sc, _, _, _, path, on, path ▸ src, by simpa [Scope.key, path] using hk, ty, ok⟩

private def Registered (js : List Job) (path : Key) (x : String) (sig : Signature) : Prop :=
  ∃ sc d p ascii, Job.install sc d p ∈ js ∧ sc.path = path ∧
    p.awaitUndefined ∧ p.unavailable = some (x, ascii, sig)

private theorem Registered.widen {js path x} (h : Registered js path x sig) (sub : js ⊆ jobs) :
    Registered jobs path x sig := by
  obtain ⟨sc, d, p, a, j, rest⟩ := h
  exact ⟨sc, d, p, a, sub j, rest⟩

private theorem waiting_step {node x} (a : Action t s node u jobs)
    (mem : (x, sig) ∈ u.pendingUndefined) :
    Registered jobs s.path x sig ∨ (x, sig) ∈ s.pendingUndefined := by
  have saved := a
  cases a with
  | @install _ span p =>
    simp only [Scope.install, List.mem_append] at mem
    rcases mem with mem | mem
    · cases h : p.awaitUndefined <;> simp [h] at mem
      obtain ⟨ascii, hp⟩ := mem
      exact .inl ⟨s, _, p, ascii, List.mem_cons_self .., rfl, h, hp⟩
    · exact .inr (List.mem_filter.mp mem).1
  | _ => exact .inr ((pending_unchanged saved (by simp)) ▸ mem)

private theorem waiting_block {ds sc x} (block : Layout t s ds u jobs)
    (job : Job.install sc d p ∈ jobs) (mem : (x, sig) ∈ sc.pendingUndefined) :
    Registered jobs sc.path x sig ∨ (s.path = sc.path ∧ (x, sig) ∈ s.pendingUndefined) := by
  induction block with
  | done => cases job
  | @step _ decl _ _ _ _ _ a tail ih =>
    rcases List.mem_append.mp job with h | h
    · obtain ⟨_, _⟩ := decl
      cases a with
      | install => cases List.mem_singleton.mp h; exact .inr ⟨rfl, mem⟩
      | value | claim => cases List.mem_singleton.mp h
      | _ => cases h
    · rcases ih h with found | ⟨path, waiting⟩
      · exact .inl (found.widen (fun _ j => List.mem_append_right _ j))
      · have same := (path_step a).symm.trans path
        rcases waiting_step a waiting with found | old
        · exact .inl (same ▸ found.widen (fun _ j => List.mem_append_left _ j))
        · exact .inr ⟨same, old⟩
  | nest _ _ _ ib ir =>
    rcases List.mem_append.mp job with h | h
    · rcases ib h with found | ⟨_, impossible⟩
      · exact .inl (found.widen (fun _ j => List.mem_append_left _ j))
      · cases impossible
    · rcases ir h with found | old
      · exact .inl (found.widen (fun _ j => List.mem_append_right _ j))
      · exact .inr old

private theorem waiting_files {x} (f : Files t reg w fs out v)
    (job : Job.install s d p ∈ f.jobs) (mem : (x, sig) ∈ s.pendingUndefined) :
    Registered f.jobs s.path x sig := by
  induction f with
  | nil => cases job
  | cons a _ ih =>
    rcases List.mem_append.mp job with h | h
    · rcases waiting_block a.layout h mem with found | ⟨_, impossible⟩
      · exact found.widen (fun _ j => List.mem_append_left _ j)
      · cases impossible
    · exact (ih h).widen (fun _ j => List.mem_append_right _ j)

theorem undefined_source (b : Build t reg w fs) {dst path xs}
    (src : InSources fs k (.directive (.termRep dst .function path xs .undefined)))
    (on : active t (.directive (.termRep dst .function path xs .undefined))) :
    ∃ (sc : Scope) (n : Surface.Name), ∃ ascii ty sig ns,
      sc.path = k ∧ sc.visible.Resolves (components path) (k ++ [n.val]) ∧
      InSources fs k (.spec n ascii ty) ∧ SpecifiesIn ns ty sig ∧
      sc.pendingUndefined.lookup n.val = some sig ∧ (k ++ [n.val], sig) ∈ b.exports.unavailable := by
  obtain ⟨sc, l, q, rfl, _, job⟩ := adapter_job b src on rfl
  have effect := unavailable_effect b job (by simp [required])
  cases effect with
  | @confirm _ _ _ x sig _ key promised _ =>
    obtain ⟨a, b', eq, _⟩ := List.lookup_eq_some_iff.mp promised
    have mem : (x, sig) ∈ sc.pendingUndefined := by simp [eq]
    obtain ⟨s, d, p, ascii, j, loc, _, pub⟩ := waiting_files b.files job mem
    obtain ⟨n, ty, form, rfl, typed, _, issued⟩ := unavailable_spec b j pub
    have spec := (install_origin b j).1
    rw [loc, form] at spec
    exact ⟨sc, n, ascii, ty, sig, _, rfl, .value key, spec, typed, promised, by
      simpa [Scope.key, loc] using issued⟩

end Silmaril.Logic.Lem.Elaboration.Proofs
