module

public import Silmaril.Logic.Lem.Elaboration.Thms

public section
namespace Silmaril.Logic.Lem.NameRestriction.Proofs
open Core Elaboration

variable {k : Key} {d : Surface.TypeDef} {ds : List Surface.TypeDef}
    {label : Surface.Name} {pat : String} {r : Rule}

theorem entries_mem (mem : d ∈ ds) (sect : d.nameSection = some (label, pat))
    (pattern : rule? pat = some r) (nontrivial : r ≠ .begins []) :
    (k ++ [d.name.val], r) ∈ entries k ds := by
  apply List.mem_filterMap.mpr
  refine ⟨d, mem, ?_⟩
  simp [sect, pattern, nontrivial]

variable {t : Surface.Target} {reg out : Registry} {w v : World} {f : Surface.File}
    {fs : List Surface.File}

theorem local_entry (a : TypedFile t reg w f v)
    (src : Occurs (.types ds) [a.name] f.decls k) (mem : d ∈ ds)
    (sect : d.nameSection = some (label, pat)) (pattern : rule? pat = some r) (nontrivial : r ≠ .begins []) :
    (k ++ [d.name.val], r) ∈ a.jobs.flatMap introduced := by
  let b : Build t reg w [f] := ⟨[f], .refl _, _, _, .cons a (.nil ..)⟩
  obtain ⟨s, l, p, path, _, job⟩ := b.adaptedJob (d := .types ds)
    ⟨f, by simp, a.name, a.named, src⟩ rfl rfl
  have act : Job.install s ⟨l, .types ds⟩ p ∈ a.jobs := by simpa [b, Files.jobs] using job
  apply List.mem_flatMap.mpr
  refine ⟨_, act, ?_⟩
  rw [introduced, path]
  exact entries_mem mem sect pattern nontrivial

theorem registry_mono (chain : Files t reg w fs out v) : reg ⊆ out := by
  induction chain with
  | nil => intro _ h; exact h
  | cons first rest ih => intro _ h; exact ih (.tail _ h)

theorem imported {x : String} {i : Interface} {jobs} {a : Key × Rule}
    (member : (x, i) ∈ reg) (visible : x ∈ accessible reg (f.imports.map components))
    (h : a ∈ i.restrictions) : a ∈ nameRules reg f jobs := by
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨(x, i), List.mem_filter.mpr ⟨member, List.contains_iff_mem.mpr visible⟩, h⟩

theorem registered (chain : Files t reg w fs out v)
    (file : f ∈ fs) {x} (name : moduleName f = some x)
    (src : Occurs (.types ds) [x] f.decls k) (mem : d ∈ ds)
    (sect : d.nameSection = some (label, pat)) (pattern : rule? pat = some r) (nontrivial : r ≠ .begins []) :
    ∃ i, (x, i) ∈ out ∧ (k ++ [d.name.val], r) ∈ i.restrictions := by
  induction chain with
  | nil => cases file
  | cons a rest ih =>
    rcases List.mem_cons.mp file with rfl | later
    · cases Option.some.inj (name.symm.trans a.named)
      exact ⟨_, registry_mono rest (.head _), local_entry a src mem sect pattern nontrivial⟩
    · exact ih later

theorem inspects_mem {rs w prev sites q} (checked : Inspects rs w prev sites) (mem : q ∈ sites) :
    ∃ before after, Alternative rs w before q.1 q.2.val after := by
  induction checked with
  | done => cases mem
  | step h _ ih =>
    cases mem with
    | head => exact ⟨_, _, h⟩
    | tail _ hm => exact ih hm

end Silmaril.Logic.Lem.NameRestriction.Proofs
