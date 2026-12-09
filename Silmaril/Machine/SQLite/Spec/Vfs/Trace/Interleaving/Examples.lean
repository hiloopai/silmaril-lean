module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Interleaving.Thms

/-! # Examples: interleavings over two VFS names

Names are `Bool`. `a₁ a₂` are `fileSize` events on `true`, `c₁ c₂` on `false`; their
paths differ, so `paths` tells them apart. -/

@[expose] public section

namespace Silmaril.Machine.SQLite.Spec.Vfs.Interleaving.Examples

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SQLite.Spec.Vfs.Interleaving

/-- A `fileSize` event on name `n` at path `p` answering `0`. -/
def size {N : Type} (n : N) (p : String) : Event N := ⟨.fileSize n p, Except.ok 0⟩

def a₁ : Event Bool := size true "a1"
def a₂ : Event Bool := size true "a2"
def c₁ : Event Bool := size false "c1"
def c₂ : Event Bool := size false "c2"

/-- The paths of a trace, an observation that separates the example events. -/
def paths {N : Type} (t : Trace N) : List String := t.map fun e => e.op.path

/-! ## Distinct interleavings of one bundle -/

/-- Two different traces ... -/
theorem interleavings_differ : [a₁, c₁] ≠ [c₁, a₁] := by
  intro h
  have := congrArg paths h
  simp [paths, a₁, c₁, size, Op.path] at this

/-- ... with the same bundle. -/
theorem interleavings_same_bundle : bundle [a₁, c₁] = bundle [c₁, a₁] := by
  funext n
  cases n <;> rfl

/-! ## Trace sets keep cross-name correlation -/

/-- Either both names see their first event, or both see their second. -/
def correlated : TraceSet Bool := {[a₁, c₁], [a₂, c₂]}

/-- The mixed bundle is in the per-name marginals of `correlated` ... -/
theorem mixed_mem_marginals : bundle [a₁, c₂] ∈ marginals correlated := by
  intro n
  cases n
  · exact ⟨[a₂, c₂], Or.inr rfl, rfl⟩
  · exact ⟨[a₁, c₁], Or.inl rfl, rfl⟩

/-- ... but not in its image under `bundle`: no trace of `correlated` pairs `a₁`
with `c₂`. -/
theorem mixed_not_mem_bundles : bundle [a₁, c₂] ∉ bundles correlated := by
  rintro ⟨t, ht, h⟩
  rcases ht with rfl | rfl
  · have := congrArg paths (congrFun h false)
    simp [paths, bundle, project, Event.vfsName, strip, Event.mapName, Op.respMapName,
      Op.mapName, Op.vfsName, Op.path, a₁, c₁, c₂, size] at this
  · have := congrArg paths (congrFun h true)
    simp [paths, bundle, project, Event.vfsName, strip, Event.mapName, Op.respMapName,
      Op.mapName, Op.vfsName, Op.path, a₁, a₂, c₂, size] at this

theorem bundles_ne_marginals : bundles correlated ≠ marginals correlated := fun h =>
  mixed_not_mem_bundles (h ▸ mixed_mem_marginals)

/-! ## Append is only an inclusion on fibers -/

/-- `[c₁, a₁]` interleaves the namewise append of `bundle [a₁]` and `bundle [c₁]` ... -/
theorem swapped_mem_traces_append :
    [c₁, a₁] ∈ traces (Bundle.concat {bundle [a₁]} {bundle [c₁]}) := by
  refine ⟨bundle [a₁], rfl, bundle [c₁], rfl, ?_⟩
  funext n
  cases n <;> rfl

/-- ... but is not a fiber of `bundle [a₁]` followed by a fiber of `bundle [c₁]`. -/
theorem swapped_not_mem_append_traces :
    [c₁, a₁] ∉ TraceSet.concat (traces {bundle [a₁]}) (traces {bundle [c₁]}) := by
  rintro ⟨t, ht, u, hu, h⟩
  have hp := perm_of_eq_bundle ht
  have hl : t.length = 1 := by simpa using hp.length_eq
  obtain ⟨e, rfl⟩ : ∃ e, t = [e] := List.length_eq_one_iff.1 hl
  have he : e = a₁ := by simpa using hp.mem_iff.1 List.mem_cons_self
  subst he
  have := congrArg paths h
  simp [paths, a₁, c₁, size, Op.path] at this
where
  perm_of_eq_bundle {t : Trace Bool} (ht : t ∈ traces {bundle [a₁]}) : t.Perm [a₁] :=
    ((bundle_eq_bundle_iff t [a₁]).1 ht).1

/-! ## Filtering to a subset of names -/

theorem restrict_true : Trace.restrict (· = true) [a₁, c₁, a₂] = [a₁, a₂] := rfl

theorem restrict_bundle :
    bundle (Trace.restrict (· = true) [a₁, c₁]) = Bundle.restrict (· = true) (bundle [a₁, c₁]) :=
  bundle_restrict _ _

/-! ## Transport -/

/-- Under the injection `some`, the new name `none` is empty. -/
theorem new_name_empty : project none (Trace.mapName some [a₁, c₁]) = [] :=
  project_mapName_of_not_mem_range some (fun _ => Option.some_ne_none _) _

/-- Under the swap of names, each projection moves with its name. -/
theorem swap_names :
    project false (Trace.mapName (Equiv.swap true false) [a₁, c₁]) = project true [a₁, c₁] := by
  rfl

/-- Collapsing both names into one: equal source bundles, different target bundles. -/
theorem collapse_separates :
    bundle (Trace.mapName (fun _ => ()) [a₁, c₁]) ≠
      bundle (Trace.mapName (fun _ => ()) [c₁, a₁]) := by
  intro h
  have := congrArg paths (congrFun h ())
  simp [paths, bundle, project, Event.vfsName, strip, Event.mapName, Op.respMapName,
    Op.mapName, Op.vfsName, Op.path, Trace.mapName, a₁, c₁, size] at this

end Silmaril.Machine.SQLite.Spec.Vfs.Interleaving.Examples
