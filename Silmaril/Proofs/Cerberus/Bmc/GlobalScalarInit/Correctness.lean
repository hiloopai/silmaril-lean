module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.Defs
public import Silmaril.Cerberus.Bmc.CoreVariadic.Defs

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit

open Silmaril.Cerberus Core Bmc Bmc.GlobalScalarInit Bmc.Preexec Bmc.CoreAdapter Bmc.CoreVariadic

variable {σ : Type}

theorem read_body_iff (e : Body) (s : Syntax) : readBody e = some s ↔ e = s.body := by
  constructor
  · intro h
    unfold readBody at h
    split at h
    · cases h
      rfl
    · contradiction
  · rintro rfl
    rfl

theorem select_iff (file : TypedFile) (converter : Sym) (s : Selected) :
    select file converter = some s ↔ Matches file converter s := by
  constructor
  · intro h
    unfold select at h
    split at h
    next g anns e hg =>
      cases he : readBody e with
      | none => simp [he, Bind.bind, Option.bind] at h
      | some syn =>
        have h' : (if valid ⟨g, anns, syn⟩ converter && runtimeSignature file converter then
            some ⟨g, anns, syn⟩ else none) = some s := by
          simpa only [he, Bind.bind, Option.bind] using h
        split at h'
        next hv =>
          cases h'
          have ⟨hk, hr⟩ := Bool.and_eq_true_iff.mp hv
          exact ⟨by rw [hg, (read_body_iff _ _).mp he]; rfl, hk, hr⟩
        next => contradiction
    next => contradiction
  · rintro ⟨hg, hv, hr⟩
    unfold select
    rw [hg]
    change (readBody s.shape.body).bind (fun syn =>
      if valid ⟨s.name, s.declared, syn⟩ converter && runtimeSignature file converter then
        some ⟨s.name, s.declared, syn⟩ else none) = some s
    rw [(read_body_iff _ _).mpr rfl]
    simp [hv, hr]

theorem project_exact (file : TypedFile) (converter : Sym) (o : Observations) (g : Projected) :
    project file converter o = some g ↔ Matches file converter g.sourceDecl ∧ g.observed = o := by
  constructor
  · intro h
    cases hs : select file converter with
    | none => simp [project, hs, Bind.bind, Option.bind] at h
    | some s =>
      have h' : (if h : o.Accepted s then some (Projected.mk s o h) else none) = some g := by
        simpa only [project, hs, Bind.bind, Option.bind] using h
      split at h'
      · cases h'
        exact ⟨(select_iff _ _ _).mp hs, rfl⟩
      · contradiction
  · rintro ⟨hm, ho⟩
    cases g with
    | mk s o' h =>
      change o' = o at ho
      subst o'
      simp [project, (select_iff _ _ _).mpr hm, h, Bind.bind, Option.bind]

theorem syntax_occurrences (s : Syntax) :
    occurrences [] s.body = [(Stage.create.path, s.createAction), (Stage.store.path, s.storeAction)] := by
  simp [Syntax.body, occurrences, Stage.path, child]

theorem walk_exact (g : Projected) :
    g.walk = (⟨[g.action .create, g.action .store], [(g.aid .create, g.aid .store)]⟩ : Fragment σ) := rfl

theorem source_exact (g : Projected) (thread : Preexec.ThreadId) (tail : SourceInput σ) :
    (g.source thread tail).actions = [g.action .create, g.action .store] ++ tail.actions ∧
      (g.source thread tail).order =
        tail.actions.reverse.map (fun a => (g.aid .store, a.id)) ++
        tail.actions.reverse.map (fun a => (g.aid .create, a.id)) ++
        [(g.aid .create, g.aid .store)] ++ tail.order ∧
      (g.source thread tail).deps = tail.deps := by
  refine ⟨rfl, ?_, rfl⟩
  simp [Projected.source, walk_exact, Projected.action, Projected.entry, cartesian, List.append_assoc, Function.comp_def]

theorem partition (g : Projected) (thread : Preexec.ThreadId) (tail : SourceInput σ)
    (ht : thread ≠ tail.initialThread) (hf : g.fresh tail) :
    (g.source thread tail).build.initialActions = g.action .create :: tail.build.initialActions ∧
      (g.source thread tail).build.actions = g.action .store :: tail.build.actions := by
  have hc : g.aid .store ≠ g.aid .create := g.checked.1.symm
  have hang : ∀ a ∈ tail.actions, (g.source thread tail).threadOf a.id = tail.threadOf a.id := by
    intro a ha
    simp [Projected.source, (hf a ha).1, (hf a ha).2]
  have hi : (tail.actions.filter fun a => (g.source thread tail).threadOf a.id == tail.initialThread) =
      tail.actions.filter fun a => tail.threadOf a.id == tail.initialThread :=
    List.filter_congr fun a ha => by rw [hang a ha]
  have ho : (tail.actions.filter fun a => !((g.source thread tail).threadOf a.id == tail.initialThread)) =
      tail.actions.filter fun a => !(tail.threadOf a.id == tail.initialThread) :=
    List.filter_congr fun a ha => by rw [hang a ha]
  have he : (g.source thread tail).threadOf (g.aid .create) = tail.initialThread := by simp [Projected.source]
  have hs : (g.source thread tail).threadOf (g.aid .store) = thread := by simp [Projected.source, hc]
  simp only [SourceInput.build, (source_exact g thread tail).1, List.cons_append, List.nil_append, List.filter_cons,
    show (g.action (σ := σ) .create).id = g.aid .create from rfl,
    show (g.action (σ := σ) .store).id = g.aid .store from rfl,
    show (g.source thread tail).initialThread = tail.initialThread from rfl, he, hs, hi, ho]
  simp [ht]

theorem no_internal_po (g : Projected) (thread : Preexec.ThreadId) (tail : SourceInput σ) (ht : thread ≠ tail.initialThread) :
    (g.aid .create, g.aid .store) ∉ (g.source thread tail).build.po := by
  have hc : g.aid .store ≠ g.aid .create := g.checked.1.symm
  intro hm
  have h := (List.mem_filter.mp hm).2
  simp [Projected.source, hc, Ne.symm ht] at h

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit
