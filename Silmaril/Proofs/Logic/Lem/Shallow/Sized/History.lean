module

public import Silmaril.Logic.Lem.Shallow.Sized.History.Meaning
public import Silmaril.Logic.Lem.Scheduling.Thms

/-! # Exact job coverage of the interleaved claim history -/

public section
namespace Silmaril.Logic.Lem.Shallow.Sized.History.Proofs
open Elaboration
variable {xs ys : List Job} {w v : World} (r : Route xs ys)

include r in
theorem ordinary : ys = xs.filter (!indexed ·) := by
  induction r with
  | done => rfl
  | keep e _ ih | family e _ ih => simp [e, ih]

theorem sites (c : Code w ys v) : (r.sites c).map Site.job = xs.filter Job.isClaim := by
  induction r generalizing w with
  | done => rfl
  | family h r ih => simp [List.filter_cons, Route.sites, Site.job, Job.isClaim, ih]
  | keep h r ih =>
    cases c <;> simp [List.filter_cons, Route.sites, Site.job, Obligation.job, Job.isClaim, ih]

theorem fixed (c : Code w ys v) :
    (r.sites c).filterMap Site.ordinary? = c.obligations := by
  induction r generalizing w with
  | done => cases c; rfl
  | family h r ih => exact ih c
  | keep h r ih => cases c <;> simp [Route.sites, Site.ordinary?, Code.obligations, ih]

variable {t : Surface.Target} {reg out : Registry} {hooks : Hooks w.rules w.types} {fs : List Surface.File}

theorem schedule (b : Chain t reg w hooks fs out v) :
    Scheduling.Schedule (reg.map Prod.fst) fs b.order := by
  induction b with
  | nil => exact .nil
  | next p picked a rest ih =>
    refine .cons ((Scheduling.pick_iff p).mp picked) a.named ?_ ih
    intro h
    obtain ⟨x, mem, eq⟩ := List.mem_map.mp h
    have ne := List.lookup_eq_none_iff.mp a.fresh x mem
    simp [eq] at ne

theorem placed (b : Chain t reg w hooks fs out v) : b.goals.map Goal.site = b.sites := by
  induction b with
  | nil => rfl
  | next p _ a rest ih =>
    simp only [Chain.goals, Chain.sites, ← a.placed, List.map_append, List.map_map, ih,
      Function.comp_def, Goal.map_site]

theorem goals (b : Chain t reg w hooks fs out v) :
    b.goals.map Goal.job = b.jobs.filter Job.isClaim := by
  induction b with
  | nil => rfl
  | next p _ a rest ih =>
    have file : a.goals.map Goal.job = a.jobs.filter Job.isClaim := by
      rw [← sites a.path a.code, ← a.placed, List.map_map]; rfl
    simp only [Chain.goals, Chain.jobs, List.map_append, List.filter_append, List.map_map, ih]
    simp only [Function.comp_def, Goal.map_job, file]

theorem occurs (b : Chain t reg w hooks fs out v) {key kind e} :
    (∃ ns, Job.claim key ns kind e ∈ b.jobs) ↔
      ∃ path ts n, InSources fs path (.claim kind ts n e) ∧
        key = path ++ [n.val] ∧ selected t (claimTargets kind ts) = true := by
  induction b with
  | nil => simp [Chain.jobs, InSources]
  | next p _ a rest ih =>
    constructor
    · rintro ⟨ns, mem⟩
      rcases List.mem_append.mp mem with m | m
      · obtain ⟨path, ts, n, occ, more⟩ := a.trace.selected.property.claim_origin m
        exact ⟨path, ts, n, ⟨p.file, p.perm.mem_iff.mpr (List.mem_cons_self ..), a.name, a.named, occ⟩, more⟩
      · obtain ⟨path, ts, n, ⟨f, incl, occ⟩, more⟩ := ih.mp ⟨ns, m⟩
        exact ⟨path, ts, n, ⟨f, p.perm.mem_iff.mpr (List.mem_cons_of_mem _ incl), occ⟩, more⟩
    · rintro ⟨path, ts, n, ⟨f, incl, name, named, occ⟩, rfl, selected⟩
      rcases List.mem_cons.mp (p.perm.mem_iff.mp incl) with eq | m
      · subst f
        cases Option.some.inj (named.symm.trans a.named)
        obtain ⟨ns, mem⟩ := a.trace.selected.property.claimed occ selected
        exact ⟨ns, List.mem_append_left _ mem⟩
      · obtain ⟨ns, mem⟩ := ih.mpr ⟨path, ts, n, ⟨f, m, name, named, occ⟩, rfl, selected⟩
        exact ⟨ns, List.mem_append_right _ mem⟩

theorem original_iff (b : Chain t reg w hooks fs out v) {key kind e} :
    (∃ q ∈ b.goals, ∃ ns, q.job = .claim key ns kind e) ↔
      ∃ path ts n, InSources fs path (.claim kind ts n e) ∧
        key = path ++ [n.val] ∧ selected t (claimTargets kind ts) = true := by
  rw [← occurs b]
  constructor
  · rintro ⟨q, h, ns, eq⟩
    have mem : q.job ∈ b.goals.map Goal.job := List.mem_map_of_mem h
    rw [eq, goals b] at mem
    exact ⟨ns, (List.mem_filter.mp mem).1⟩
  · rintro ⟨ns, h⟩
    have mem : Job.claim key ns kind e ∈ b.goals.map Goal.job := by
      rw [goals b]; exact List.mem_filter.mpr ⟨h, rfl⟩
    obtain ⟨q, m, eq⟩ := List.mem_map.mp mem
    exact ⟨q, m, ns, eq⟩

variable {ss : Sources} (b : Linked t ss) (q : Goal b.world)

theorem curried_eq : q.curried b = q.Holds b := by
  cases q with
  | fixed x => exact curriedOrigin_eq x
  | family x f => exact (x.curriedAt_eq _).trans (propext (x.sourceAt_iff (b.operations f).types).symm)
  | conditional _ _ _ _ _ x f => exact x.curried_eq (b.operations f)

theorem models_iff :
    Development.runtime b.world ∈ (Core.plain.room b.world.frag).modelsOf (q.sentences b) ↔ q.Holds b := by
  cases q with
  | fixed q =>
    change (∀ s ∈ (Goal.fixed q).sentences b, s.holds (Development.runtime b.world)) ↔ _
    simp only [Goal.sentences, Set.mem_singleton_iff, forall_eq]
    exact Development.obligation_origin q
  | family q f =>
    rw [Goal.family_models_iff, Development.runtime_reduct]
    exact (q.holdsAt_iff (b.operations f)).symm.trans (q.sourceAt_iff _).symm
  | conditional _ _ _ _ _ q f =>
    rw [Goal.conditional_models_iff, Development.runtime_reduct]
    exact q.ground_iff (b.operations f)

end Silmaril.Logic.Lem.Shallow.Sized.History.Proofs
