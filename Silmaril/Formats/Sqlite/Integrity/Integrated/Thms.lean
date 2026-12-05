module
public import Silmaril.Formats.Sqlite.Integrity.Integrated.Defs
import Silmaril.Proofs.Formats.Sqlite.Integrity.Integrated.Check

/-! # The integrated verdicts are exact for their specifications

For every interpretation and every file's bytes:

* `check_pass_iff`: `check profile interp file = .pass` exactly when the
  profile's specification (`QuickSpec`, `FullSpec`) holds;
* `check_unsupported_iff`: `unsupported` exactly when no extraction succeeds
  (`¬ Supported`), and `check_invalid_iff`: `invalid` exactly when one does and
  the specification fails. So an incomplete extraction is never `invalid`;
* `check_full_eq_quick`: on this class the two profiles give the same verdict;
* `extract?_eq_ok_iff`: the walk returns exactly the extraction `Extracted`
  describes, and `Extracted.unique`: there is at most one.

The executable check uses structurally recursive traversals (`nodesOf`,
`rowsOf`, `orderedOk`), proved equal to the `Tree` ones. `certify` checks a
supplied extraction instead of walking, and is sound (`Extracted.of_certify`). -/
public section
namespace Silmaril.Formats.Sqlite.Integrity.Integrated

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.Tree (BTree TableTree TablePage)

/-! ## Traversals -/

theorem nodesOf_eq (tree : BTree) : nodesOf tree = tree.nodes :=
  Proofs.Formats.Sqlite.Integrity.Integrated.nodesOf_eq tree

theorem rowsOf_eq (tree : BTree) : rowsOf tree = tree.rows :=
  Proofs.Formats.Sqlite.Integrity.Integrated.rowsOf_eq tree

theorem pagesOf_eq (tree : BTree) : pagesOf tree = tree.pages :=
  Proofs.Formats.Sqlite.Integrity.Integrated.pagesOf_eq tree

theorem orderedOk_iff (tree : BTree) : orderedOk tree = true ↔ tree.Ordered :=
  Proofs.Formats.Sqlite.Integrity.Integrated.orderedOk_iff tree

/-- The ownership claims are the freelist's trunk and leaf pages and every
page of every extracted tree. -/
theorem claims_pages (e : Extraction) :
    e.claims.pages = e.freelist.trunks ++ e.freelist.leaves ++ e.trees.flatMap BTree.pages :=
  Proofs.Formats.Sqlite.Integrity.Integrated.claims_pages e

/-! ## Extraction -/

theorem extract?_eq_ok_iff (interp : Interpretation) (file : Bytes) (e : Extraction) :
    extract? interp file = .ok e ↔ Extracted interp file e :=
  Proofs.Formats.Sqlite.Integrity.Integrated.extract?_eq_ok_iff interp file e

/-- A file has at most one extraction. -/
theorem Extracted.unique {interp : Interpretation} {file : Bytes} {a b : Extraction}
    (ha : Extracted interp file a) (hb : Extracted interp file b) : a = b :=
  Proofs.Formats.Sqlite.Integrity.Integrated.extracted_unique ha hb

/-- A gap exactly when the file is outside the class. -/
theorem extract?_eq_error_iff (interp : Interpretation) (file : Bytes) :
    (∃ gap, extract? interp file = .error gap) ↔ ¬ Supported interp file :=
  Proofs.Formats.Sqlite.Integrity.Integrated.extract?_eq_error_iff interp file

/-- Catalog and root completeness: the trees claimed for ownership are page 1
and the root of every schema object, each once, in schema order (stock's
`aRoot`, `sqlite3.c` 147084–147094, here without indexes). -/
theorem Extracted.roots {interp : Interpretation} {file : Bytes} {e : Extraction}
    (h : Extracted interp file e) :
    e.claims.trees.map (·.root) = 1 :: (e.objects interp).map (·.row.rootPage) :=
  Proofs.Formats.Sqlite.Integrity.Integrated.roots h

/-- Each table's rows, across all its leaves, have strictly increasing rowids. -/
theorem Extracted.rowids_lt {interp : Interpretation} {file : Bytes} {e : Extraction}
    (h : Extracted interp file e) :
    ∀ entry ∈ e.tableTrees interp,
      ((entry.2.rows.filterMap Cell.rowid).map Int64.toInt).Pairwise (· < ·) :=
  Proofs.Formats.Sqlite.Integrity.Integrated.rowids_lt h

/-! ## Checks and verdicts -/

theorem quickFailure?_eq_none_iff (interp : Interpretation) (e : Extraction) :
    quickFailure? interp e = none ↔ Checks interp e :=
  Proofs.Formats.Sqlite.Integrity.Integrated.quickFailure?_eq_none_iff interp e

theorem check_pass_iff (profile : Profile) (interp : Interpretation) (file : Bytes) :
    check profile interp file = .pass ↔ Spec profile interp file :=
  Proofs.Formats.Sqlite.Integrity.Integrated.check_pass_iff profile interp file

theorem check_unsupported_iff (profile : Profile) (interp : Interpretation) (file : Bytes) :
    (∃ gap, check profile interp file = .unsupported gap) ↔ ¬ Supported interp file :=
  Proofs.Formats.Sqlite.Integrity.Integrated.check_unsupported_iff profile interp file

theorem check_invalid_iff (profile : Profile) (interp : Interpretation) (file : Bytes) :
    (∃ failure, check profile interp file = .invalid failure) ↔
      Supported interp file ∧ ¬ Spec profile interp file :=
  Proofs.Formats.Sqlite.Integrity.Integrated.check_invalid_iff profile interp file

/-- In the class, the verdict is never `unsupported`. -/
theorem check_ne_unsupported (profile : Profile) (interp : Interpretation) (file : Bytes)
    (h : Supported interp file) (gap : Gap) : check profile interp file ≠ .unsupported gap :=
  fun hc => (check_unsupported_iff profile interp file).mp ⟨gap, hc⟩ h

/-- Without indexes and WITHOUT ROWID tables, `integrity_check` adds nothing
to `quick_check`: the two verdicts agree on every file. -/
theorem check_full_eq_quick (interp : Interpretation) (file : Bytes) :
    check .full interp file = check .quick interp file :=
  Proofs.Formats.Sqlite.Integrity.Integrated.check_full_eq_quick interp file

theorem fullSpec_iff_quickSpec (interp : Interpretation) (file : Bytes) :
    FullSpec interp file ↔ QuickSpec interp file :=
  Proofs.Formats.Sqlite.Integrity.Integrated.fullSpec_iff_quickSpec interp file

/-- A quick pass means the landed ownership classifier answers `owned` on the
extraction's claims. -/
theorem QuickSpec.owned {interp : Interpretation} {file : Bytes} (h : QuickSpec interp file) :
    ∃ e, Extracted interp file e ∧ Ownership.classify e.frame e.claims = .owned :=
  Proofs.Formats.Sqlite.Integrity.Integrated.quickSpec_owned h

/-! ## Recorded extractions -/

/-- `certifyShape` and the per-page checks give `Extracted`: the page checks
can be stated (and kernel-checked) one page at a time. -/
theorem Extracted.of_certifyShape {interp : Interpretation} {file : Bytes} {e : Extraction}
    (h : certifyShape interp file e = true)
    (pages : ∀ tree ∈ e.trees, ∀ entry ∈ nodesOf tree,
      pageAtOk file e.header entry.1 entry.2 = true) : Extracted interp file e :=
  Proofs.Formats.Sqlite.Integrity.Integrated.extracted_of_certifyShape h pages

theorem Extracted.of_certify {interp : Interpretation} {file : Bytes} {e : Extraction}
    (h : certify interp file e = true) : Extracted interp file e :=
  Proofs.Formats.Sqlite.Integrity.Integrated.extracted_of_certify h

/-- A certified extraction whose checks pass gives the file a quick pass. -/
theorem check_quick_of_extracted {interp : Interpretation} {file : Bytes} {e : Extraction}
    (h : Extracted interp file e) (checks : quickFailure? interp e = none) :
    check .quick interp file = .pass :=
  (check_pass_iff .quick interp file).mpr ⟨e, h, (quickFailure?_eq_none_iff interp e).mp checks⟩

end Silmaril.Formats.Sqlite.Integrity.Integrated
