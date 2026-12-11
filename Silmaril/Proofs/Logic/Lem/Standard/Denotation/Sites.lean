module

public import Silmaril.Logic.Lem.Standard.Denotation.Sites

namespace Silmaril.Logic.Lem.Standard.Denotation.Proofs
open Core Elaboration Development CrossTarget.Scheduled

variable {w u v z : World}

private theorem prepend {e : Extension u z} {l : Extension u v} {r : Extension v z}
    (h : Cut e l r) (f : Extension w u) : Cut (f.comp e) (f.comp l) r :=
  ⟨congrArg (f.hom.comp ·) h.hom, fun P C => h.contract P (follow P f C)⟩

private theorem append {e : Extension w v} {l : Extension w u} {r : Extension u v}
    (h : Cut e l r) (f : Extension v z) : Cut (e.comp f) l (r.comp f) :=
  ⟨congrArg (·.comp f.hom) h.hom, fun P C => congrArg (follow P f) (h.contract P C)⟩

private theorem code_cut {js} (c : Code w js v) (f : Extension v z)
    {a} (h : a ∈ codeSites f c) : ∃ pre, Cut (c.extension.comp f) pre a.through := by
  induction c with
  | done => cases h
  | claim _ _ ih => exact ih f h
  | @defn u _ _ ns spec e _ sig t _ fresh _ ih =>
    obtain ⟨pre, cut⟩ := ih f h
    let step := Extension.add _ _ sig.scheme t.term fresh.1 (Shape.exportKey u ns spec e sig)
    have h := prepend cut step
    exact ⟨step.comp pre, h.hom, h.contract⟩
  | install i _ _ ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨.id _, rfl, fun _ _ => rfl⟩
    · obtain ⟨pre, cut⟩ := ih f h
      have h := prepend cut i.extension
      exact ⟨i.extension.comp pre, h.hom, h.contract⟩

public theorem site_cut {t reg fs out} (files : Files t reg w fs out z)
    {a} (h : a ∈ sites files) : ∃ pre, Cut files.extension pre a.through := by
  induction files with
  | nil => cases h
  | cons b tail ih =>
    rcases List.mem_append.mp h with h | h
    · exact code_cut b.code tail.extension h
    · obtain ⟨pre, cut⟩ := ih h
      exact ⟨_, prepend cut b.code.extension⟩

private theorem code_site {js s d p} (c : Code w js v) (f : Extension v z)
    (h : Job.install s d p ∈ js) : ∃ a ∈ codeSites f c, a.job = Job.install s d p := by
  induction c with
  | done => cases h
  | claim _ _ ih | defn _ _ _ _ _ ih => exact ih f ((List.mem_cons.mp h).resolve_left (by intro h; cases h))
  | install i _ _ ih =>
    rcases List.mem_cons.mp h with eq | h
    · exact ⟨_, .head _, eq.symm⟩
    · obtain ⟨a, ha, eq⟩ := ih f h
      exact ⟨a, .tail _ ha, eq⟩

public theorem job_site {t reg fs out s d p} (files : Files t reg w fs out z)
    (h : Job.install s d p ∈ files.jobs) : ∃ a ∈ sites files, a.job = Job.install s d p := by
  induction files with
  | nil => cases h
  | cons b tail ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨a, ha, eq⟩ := code_site b.code tail.extension h
      exact ⟨a, List.mem_append_left _ ha, eq⟩
    · obtain ⟨a, ha, eq⟩ := ih h
      exact ⟨a, List.mem_append_right _ ha, eq⟩

public theorem introduction (e : Extension w z) {k s} {c : z.frag.Const s}
    (fresh : w.lookup k = none) (found : z.lookup k = some ⟨s, c⟩) : Introduction e k s c := by
  induction e generalizing s with
  | id | note | replace => cases fresh.symm.trans found
  | add u j t body h g =>
    by_cases eq : k = j
    · subst j
      simp only [World.extend, ↓reduceIte] at found
      cases Option.some.inj found
      exact .defined (.id _) body h g (.id _) ⟨rfl, fun _ _ => rfl⟩ rfl
    · simp [World.extend, eq, fresh] at found
  | install u p ok =>
    cases name : p.names k with
    | none => simp [World.install, World.batch, name, fresh] at found
    | some x =>
      obtain ⟨t, y⟩ := x
      simp only [World.install, World.batch, name, Entry.map] at found
      cases Option.some.inj found
      exact .primitive (.id _) p ok y (.id _) ⟨rfl, fun _ _ => rfl⟩ name rfl
  | @comp _ mid _ a b ia ib =>
    cases lookup : mid.lookup k with
    | none =>
      cases ib lookup found with
      | defined l u h g r cut eq => exact .defined (a.comp l) u h g r (prepend cut a) eq
      | primitive l p ok x r cut name eq => exact .primitive (a.comp l) p ok x r (prepend cut a) name eq
    | some x =>
      obtain ⟨t, y⟩ := x
      cases Option.some.inj ((b.lookup lookup).symm.trans found)
      cases ia fresh lookup with
      | defined l u h g r cut eq =>
        exact .defined l u h g (r.comp b) ⟨(append cut b).hom, (append cut b).contract⟩ (congrArg (b.hom _) eq)
      | primitive l p ok x r cut name eq =>
        exact .primitive l p ok x (r.comp b) ⟨(append cut b).hom, (append cut b).contract⟩ name (congrArg (b.hom _) eq)

public theorem published {z} (a : Site z) {x} (hx : x ∈ a.pub.values) :
    ∃ (s : Scheme) (c : a.after.frag.Const s), Introduction a.install.extension (a.scope.key x) s c ∧
      z.lookup (a.scope.key x) = some ⟨s, a.suffix.hom s c⟩ := by
  have h := a.provided
  simp only [Publication.provided, Bool.and_eq_true] at h
  have hv := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.1.1 x hx)
  cases eq : a.after.lookup (a.scope.key x) with
  | none => rw [eq] at hv; cases hv.2
  | some v =>
    obtain ⟨s, c⟩ := v
    exact ⟨s, c, introduction _ (Option.isNone_iff_eq_none.mp hv.1) eq, a.suffix.lookup eq⟩

end Silmaril.Logic.Lem.Standard.Denotation.Proofs
