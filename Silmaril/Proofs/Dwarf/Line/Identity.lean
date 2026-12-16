module

public import Silmaril.Dwarf.Line.Defs
import Silmaril.Proofs.Dwarf.Line.Files
import Silmaril.Proofs.Dwarf.Line.Unit
import Silmaril.Proofs.Dwarf.Line.Matrix

public section
namespace Silmaril.Proofs.Dwarf.Line
open Silmaril.Dwarf Silmaril.Dwarf.Line

variable {image : Image} {start : Nat} {history : History} {ut : UnitTable} {obs : Inputs}

theorem numbers_cover {v : Version} {fs : Array File} {n : Nat} {f : File}
    (found : v.file? fs n = some f) : ∃ i ∈ List.range fs.size, v.number i = n := by
  cases v with
  | v4 =>
    cases n with
    | zero => contradiction
    | succ i =>
      obtain ⟨bound, _⟩ := Array.getElem?_eq_some_iff.mp found
      exact ⟨i, List.mem_range.mpr bound, rfl⟩
  | v5 =>
    obtain ⟨bound, _⟩ := Array.getElem?_eq_some_iff.mp found
    exact ⟨n, List.mem_range.mpr bound, rfl⟩

theorem checkFile_sound {t : Table} {n : Nat}
    (evidence : Witnessed history image (image.id start) obs) (ok : checkFile t obs n = true) :
    ∃ id src, (∀ id', history.assigned n id' ↔ id' = id) ∧
      (∀ src', history.opened id src' ↔ src' = src) ∧ NamesInput t obs.invocation.imageDir n src := by
  unfold checkFile at ok
  split at ok
  · rename_i f key id hf hk ha
    split at ok
    · contradiction
    · rename_i src hr
      obtain ⟨path, fields⟩ := of_decide_eq_true ok
      exact ⟨id, src, evidence.assigned _ _ ha, evidence.opened _ _ hr,
        f, key, hf, hk, (resolvePosix_iff ..).mp path, fields⟩
  · contradiction

theorem checked_primary (evidence : Witnessed history image (image.id start) obs)
    (ok : checkPrimary ut obs = true) :
    ∃ src, history.opened obs.invocation.primary src ∧
      history.assigned (ut.table.header.version.number 0) obs.invocation.primary ∧
      Primary ut obs.invocation src := by
  simp only [checkPrimary] at ok
  split at ok
  · rename_i f src hf hr
    obtain ⟨ha, cwd, name, path⟩ := of_decide_eq_true ok
    exact ⟨src, (evidence.opened _ _ hr _).mpr rfl, (evidence.assigned _ _ ha _).mpr rfl,
      (anchor_iff ..).mp cwd, (resolvePosix_iff ..).mp path, f, hf, name⟩
  · contradiction

theorem checkInputs_sound (evidence : Witnessed history image (image.id start) obs)
    (ok : checkInputs ut obs = true) : Identified history image start ut obs.invocation := by
  simp only [checkInputs, Bool.and_eq_true, List.all_eq_true] at ok
  refine ⟨evidence.emitted, checked_primary evidence ok.1.1, ?_, ?_⟩
  · intro n f found
    obtain ⟨i, hi, rfl⟩ := numbers_cover found
    exact checkFile_sound evidence (ok.1.2 i hi)
  · intro row mem
    exact of_decide_eq_true (ok.2 (.row row) mem)

theorem checkUnit_sound (evidence : Witnessed history image (image.id start) obs)
    (ok : checkUnit image start obs = .ok ut) :
    Linked image start ut ∧ Identified history image start ut obs.invocation := by
  simp only [checkUnit, ok_bind] at ok
  obtain ⟨u, hu, ok⟩ := ok
  split at ok
  · cases Except.ok.inj ok
    exact ⟨openUnit_sound hu, checkInputs_sound evidence (by assumption)⟩
  · contradiction

theorem row_identity {inv : Invocation} {r : Row}
    (h : Identified history image start ut inv) (mem : .row r ∈ ut.table.matrix.entries) :
    ∃ id src, history.assigned r.regs.file id ∧ history.opened id src ∧
      r.key.Names inv.imageDir src.path ∧
      ∀ j other, history.assigned r.regs.file j → history.opened j other → j = id ∧ other = src := by
  obtain ⟨has, key⟩ := h.rows _ mem
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp has
  obtain ⟨id, src, allocation, read, _, k, _, hk, path, _⟩ := h.files _ _ hf
  cases Option.some.inj (hk.symm.trans key)
  refine ⟨id, src, (allocation _).mpr rfl, (read _).mpr rfl, path, ?_⟩
  intro j other hj hr
  cases (allocation _).mp hj
  exact ⟨rfl, (read _).mp hr⟩

end Silmaril.Proofs.Dwarf.Line
