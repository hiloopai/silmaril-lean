module

public import Silmaril.Proofs.Logic.Lem.Elaboration.Link
public import Silmaril.Proofs.Logic.Lem.Elaboration.Runtime
public import Silmaril.Logic.Lem.Elaboration.Defs

public section
namespace Silmaril.Logic.Lem.Elaboration.Proofs
open Core

variable {w v z : World} {k : Key} {ns : Namespace} {spec : Option Signature} {e : Surface.Expr}

theorem defines_add (sig : Signature) (body : Checked w ns sig.params [] Fin.elim0 e.val sig.result)
    (agree : Admitted w ns e.val spec sig body.term) (fresh : w.lookup k = none)
    {group : Option (Shape.Scheme sig.scheme)} (tail : Extension (w.extend k sig.scheme body.term group) v) : Defines v k ns spec e := by
  let f := (Extension.add w k sig.scheme body.term fresh group).comp tail
  let sym : (w.extend k sig.scheme body.term).frag.Const sig.scheme := .inr .fresh
  refine ⟨sig, w, body.term, f, tail.hom _ sym, agree, fresh, body.lowers, ?_, ?_, ?_, ?_⟩
  · rw [Term.erase_map]
    exact transport f body.lowers
  · have h : (w.extend k sig.scheme body.term).lookup k = some ⟨sig.scheme, sym⟩ := by
      simp [World.extend, sym]
    exact lookup tail k _ h
  · intro δ
    exact congrFun (congrFun (congrFun (runtimeAt tail rfl) sig.scheme) sym) δ
  · intro D δ
    letI := D
    exact congrFun (congrFun (congrFun (reduct tail) sig.scheme) sym) δ

theorem code_defines {jobs : List Job} (code : Code w jobs v) (tail : Extension v z)
    (h : Job.definition k ns spec e ∈ jobs) : Defines z k ns spec e := by
  induction code with
  | done => cases h
  | install _ _ _ ih | claim _ _ ih => exact ih tail ((List.mem_cons.mp h).resolve_left (by simp))
  | defn sig b agrees fresh rest ih =>
    rcases List.mem_cons.mp h with eq | mem
    · cases eq
      exact defines_add sig b agrees fresh.1 (rest.extension.comp tail)
    · exact ih tail mem

variable {target : Surface.Target} {reg out : Registry} {fs : List Surface.File}

theorem definitions (files : Files target reg w fs out v) (h : Job.definition k ns spec e ∈ files.jobs) :
    Defines v k ns spec e := by
  induction files with
  | nil => cases h
  | cons a rest ih =>
    rcases List.mem_append.mp h with h | h
    · exact code_defines a.code rest.extension h
    · exact ih h

private theorem inferred_add (sig : Signature) (body : Checked w ns sig.params [] Fin.elim0 e.val sig.result)
    (agree : Admitted w ns e.val none sig body.term) (fresh : w.lookup k = none)
    (g : Option {x : Shape.Scheme sig.scheme // Shape.Of w ns sig.params [] Fin.elim0 (.empty _) e.val x})
    (tail : Extension (w.extend k sig.scheme body.term (g.map Subtype.val)) v) (hw : w.inferredBound)
    {b : Shape.Binding} (stored : v.inferred.lookup k = some b) : Shape.InferredOrigin v k ns e b := by
  have atKey : (w.extend k sig.scheme body.term (g.map Subtype.val)).lookup k =
      some ⟨sig.scheme, .inr .fresh⟩ := by simp [World.extend]
  rw [inferred_lookup tail atKey] at stored
  cases g with
  | none =>
    obtain ⟨c, hc⟩ := hw k b stored
    rw [fresh] at hc
    cases hc
  | some x =>
    simp [World.extend] at stored
    exact ⟨w, sig, body.term, x.val, tail, fresh, stored.symm, agree, body.lowers,
      x.property, lookup tail k _ atKey⟩

private theorem inferred_code {jobs : List Job} (code : Code w jobs v) (tail : Extension v z)
    (hw : w.inferredBound) (h : Job.definition k ns none e ∈ jobs)
    {b : Shape.Binding} (stored : z.inferred.lookup k = some b) : Shape.InferredOrigin z k ns e b := by
  induction code with
  | done => cases h
  | claim _ _ ih => exact ih tail hw ((List.mem_cons.mp h).resolve_left (by simp))
  | install i _ _ ih => exact ih tail (inferred_bound i.extension hw) ((List.mem_cons.mp h).resolve_left (by simp))
  | defn sig t ok fresh rest ih =>
    rcases List.mem_cons.mp h with eq | mem
    · cases eq
      exact inferred_add sig t ok fresh.1 (Shape.inferExport _ _ _ _ _) (rest.extension.comp tail) hw stored
    · exact ih tail (inferred_bound (.add _ _ sig.scheme t.term fresh.1 _) hw) mem

theorem inferred_files (files : Files target reg w fs out v) (hw : w.inferredBound)
    (job : Job.definition k ns none e ∈ files.jobs) {b : Shape.Binding}
    (stored : v.inferred.lookup k = some b) : Shape.InferredOrigin v k ns e b := by
  induction files with
  | nil => cases job
  | cons a rest ih =>
    rcases List.mem_append.mp job with h | h
    · exact inferred_code a.code rest.extension hw h stored
    · exact ih (inferred_bound a.code.extension hw) h stored

private theorem code_valid {jobs} (code : Code w jobs v) (ok : w.validFamilies) :
    v.validFamilies := by
  induction code with
  | done => exact ok
  | claim _ _ ih => exact ih ok
  | defn sig t _ fresh _ ih => exact ih (extend_valid sig.scheme t.term ok fresh.2)
  | install i supplied _ ih =>
    have families := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp supplied).1).2
    exact ih (Bool.and_eq_true_iff.mp families).1

theorem files_valid (files : Files target reg w fs out v) (ok : w.validFamilies) :
    v.validFamilies := by
  induction files with
  | nil => exact ok
  | cons a _ ih => exact ih (code_valid a.code ok)

private theorem installed {s d p} (i : CheckedInstallation w s d p)
    (ok : p.provided s w i.world) (tail : Extension i.world z) : Installed z s d p := by
  obtain ⟨supplied, names⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨vals, sized⟩ := Bool.and_eq_true_iff.mp supplied
  refine ⟨w, i, tail, ?_, ?_, ?_⟩
  · intro x hx
    have g := List.all_eq_true.mp vals x hx
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at g
    cases hc : i.world.lookup (s.key x) with
    | none => simp [hc] at g
    | some c =>
      refine ⟨g.1, c, rfl, lookup tail _ _ hc, ?_⟩
      intro sig hs
      have hp : s.pending.lookup x = some sig := hs
      simpa [hc, hp] using g.2
  · intro x hx
    have g := List.all_eq_true.mp (Bool.and_eq_true_iff.mp sized).2 x hx
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at g
    cases hc : i.world.familyAt (s.key x) with
    | none => simp [hc] at g
    | some c =>
      refine ⟨g.1, c, rfl, tail.family hc, ?_⟩
      intro sig hs
      have hp : s.pendingFamilies.lookup x = some sig := hs
      simpa [hc, hp] using g.2
  · rintro ⟨x, k⟩ hx
    have g := List.all_eq_true.mp names (x, k) hx
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at g
    rcases g with g | g
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp g.2
      exact .inl ⟨g.1, c, hc, lookup tail _ _ hc⟩
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp g.2
      exact .inr ⟨g.1, c, hc, tail.family hc⟩

private theorem code_installs {s d p jobs} (code : Code w jobs v) (tail : Extension v z)
    (h : Job.install s d p ∈ jobs) : Installed z s d p := by
  induction code with
  | done => cases h
  | defn _ _ _ _ _ ih | claim _ _ ih => exact ih tail ((List.mem_cons.mp h).resolve_left (by simp))
  | install i ok rest ih =>
    rcases List.mem_cons.mp h with eq | mem
    · cases eq
      exact installed i ok (rest.extension.comp tail)
    · exact ih tail mem

theorem installs {s d p} (files : Files target reg w fs out v) (h : Job.install s d p ∈ files.jobs) :
    Installed v s d p := by
  induction files with
  | nil => cases h
  | cons a rest ih =>
    rcases List.mem_append.mp h with h | h
    · exact code_installs a.code rest.extension h
    · exact ih h

theorem code_obligations {jobs : List Job} (code : Code w jobs v) :
    code.obligations.map Obligation.job = jobs.filter Job.isClaim := by
  induction code with
  | done => rfl
  | install _ _ _ ih | defn _ _ _ _ _ ih => simpa [Code.obligations, Job.isClaim] using ih
  | claim _ _ ih => simp [Code.obligations, Obligation.job, List.filter_cons, Job.isClaim, ih]

theorem obligations (files : Files target reg w fs out v) :
    files.obligations.map Obligation.job = files.jobs.filter Job.isClaim := by
  induction files with
  | nil => rfl
  | cons a rest ih =>
    simp only [Files.obligations, Files.jobs, List.map_append, List.filter_append, ih, List.map_map]
    rw [← code_obligations a.code]
    rfl

private theorem concrete_map (f : Extension w v) (c : Obligation w) :
    (c.map f).concrete? = c.concrete?.map (Claim.map f) := by
  cases c with | mk _ _ _ _ _ body _ => cases body <;> rfl

theorem concrete_claims (files : Files target reg w fs out v) :
    files.claims = files.obligations.filterMap Obligation.concrete? := by
  induction files with
  | nil => rfl
  | cons a rest ih =>
    simp only [Files.claims, Code.claims, Files.obligations, List.filterMap_append, ih,
      List.filterMap_map, List.map_filterMap, Function.comp_def, concrete_map]

theorem obligation_mem (files : Files target reg w fs out v) {c : Claim v}
    (h : c ∈ files.claims) : c.obligation ∈ files.obligations := by
  rw [concrete_claims, List.mem_filterMap] at h
  obtain ⟨⟨_, _, _, _, _, body, _⟩, hm, eq⟩ := h
  cases body with
  | schema => cases eq
  | concrete => cases Option.some.inj eq; exact hm

private theorem accessible_iff {x : String} {paths : List Key} :
    x ∈ accessible reg paths ↔
      ∃ name i, [name] ∈ paths ∧ reg.lookup name = some i ∧ (x = name ∨ x ∈ i.requires) := by
  unfold accessible
  rw [List.mem_eraseDups, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, h⟩
    cases p with
    | nil => cases h
    | cons n ns =>
      cases ns with
      | cons => cases h
      | nil =>
        cases hi : reg.lookup n with
        | none => simp [hi] at h
        | some i => exact ⟨n, i, hp, hi, by simpa [hi] using h⟩
  · rintro ⟨n, i, hp, hi, h⟩
    exact ⟨[n], hp, by simpa [hi] using h⟩

theorem visible_files {f : Surface.File} {name x : String} {m : Namespace} :
    (x, m) ∈ (startScope reg f name).visible.modules ↔
      (∃ i, (x, i) ∈ reg ∧ i.exports = m) ∧
      ∃ p ∈ f.imports, ∃ i, p.rest = [] ∧ reg.lookup p.root.val = some i ∧
        (x = p.root.val ∨ x ∈ i.requires) := by
  simp only [startScope, publicNames, Namespace.mk, Namespace.modules, List.mem_map, List.mem_filter,
    List.contains_iff_mem, accessible_iff]
  constructor
  · rintro ⟨⟨y, j⟩, ⟨hm, n, i, ⟨p, hp, path⟩, hi, h⟩, eq⟩
    cases eq
    have e : p.root.val = n ∧ p.rest = [] := by simpa [components] using path
    cases e.1
    exact ⟨⟨j, hm, rfl⟩, p, hp, i, e.2, hi, h⟩
  · rintro ⟨⟨j, hm, rfl⟩, p, hp, i, empty, hi, h⟩
    exact ⟨(x, j), ⟨hm, p.root.val, i, ⟨p, hp, by simp [components, empty]⟩, hi, h⟩, rfl⟩

theorem ordered (files : Files target reg w fs out v) : Ordered (reg.map Prod.fst) fs := by
  induction files with
  | nil => exact .nil
  | cons a _ ih =>
    refine .cons a.named ?_ ?_ ih
    · intro h
      obtain ⟨p, hp, e⟩ := List.mem_map.mp h
      have ne := List.lookup_eq_none_iff.mp a.fresh p hp
      simp [e] at ne
    · intro x hx
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (a.ready x hx)
      obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp hm
      simp [eq]

theorem linkSources_ok {ss : Sources} {b : Development target fs}
    (p : parseSources ss = .ok fs) (h : linkFiles target fs = .ok b) :
    linkSources target ss = .ok ⟨fs, p, b⟩ := by
  unfold linkSources
  split
  · rename_i err eq
    cases eq.symm.trans p
  · rename_i xs eq
    cases Except.ok.inj (eq.symm.trans p)
    rw [h]
    rfl

end Silmaril.Logic.Lem.Elaboration.Proofs
