module

public import Silmaril.Formats.Sqlite.Vacuum.DenseRowid.Defs

public section
namespace Silmaril.Proofs.Formats.Sqlite.Vacuum.DenseRowid

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Vacuum Silmaril.Formats.Sqlite.Vacuum.DenseRowid

variable {xs ys zs : Rows}

theorem unique (h : Ranked xs ys) (g : Ranked xs zs) : ys = zs := by
  have eq := h.2.2.trans g.2.2.symm
  apply List.ext_getElem (by simpa using congrArg List.length eq)
  intro i hi hj
  have atPos := List.getElem_of_eq eq (i := i) (by simpa using hi)
  simp only [List.getElem_map, Prod.mk.injEq, Int64.toInt_inj] at atPos
  exact Prod.ext atPos.1 atPos.2

variable {source output : Bytes} {input obs : ResolvedPlan.Metadata} {limits : BTree.Wire.Tree.Limits}
variable {before : ResolvedPlan.Verified source input limits} {into? : Option String}

theorem exact_iff (c : Candidate before output obs into?) :
    InPlace.Transition before.db c.after.db ↔ c.fresh.rows = c.old.rows := by
  constructor
  · intro h
    have eq := congrArg Observation.objects h.1
    rw [c.fresh.catalog, c.old.catalog] at eq
    have same := congrArg CatalogEntry.contents? (List.cons.inj eq).1
    simpa only [c.fresh.contents, c.old.contents, Option.some.injEq, Contents.table.injEq] using same
  · intro h
    refine ⟨?_, c.headers⟩
    rw [c.observation, h, Single.withRows, ← c.old.contents, ← c.old.catalog]

end Silmaril.Proofs.Formats.Sqlite.Vacuum.DenseRowid
