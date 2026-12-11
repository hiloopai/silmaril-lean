module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Report.Defs
import Silmaril.Proofs.Logic.Lem.Reconstruction.Whole.Readings

public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole.Proofs
open Elaboration
variable {P : Profile} {A : Alignment P} {r : Option Rules} {D : Core.TypeModel} (R : ReaderAt A r D)
  {w v : World} {js : List Job}

theorem positions (c : Code w js v) (hr : w.rules = r) (hd : w.types = D) (idx file j) :
    (R.reportCode c hr hd idx file j).map (fun x => (x.fileIndex, x.filename, x.job, x.jobIndex)) =
      (js.zipIdx j).map (fun x => (idx, file, x)) := by
  induction c generalizing j <;> simp [ReaderAt.reportCode, *]
  case defn ih => erw [ih hr hd]

private theorem rows (c : Code w js v) (hr : w.rules = r) (hd : w.types = D) (idx file j) :
    (R.reportCode c hr hd idx file j).map JobResult.job = js := by
  induction c generalizing j <;> simp [ReaderAt.reportCode, *]
  case defn ih => erw [ih hr hd]

theorem report_jobs {t reg fs out} (c : Files t reg w fs out v) (hr : w.rules = r) (hd : w.types = D) (idx) :
    (R.reportFiles c hr hd idx).map JobResult.job = c.jobs := by
  induction c generalizing idx <;> simp [ReaderAt.reportFiles, Files.jobs, rows, *]

private theorem indices (c : Code w js v) (hr : w.rules = r) (hd : w.types = D) (idx file) :
    (R.reportCode c hr hd idx file).map (fun x => (x.fileIndex, x.jobIndex)) =
      (List.range js.length).map (idx, ·) := by
  have h := positions R c hr hd idx file 0
  rw [List.range_eq_range', ← List.zipIdx_map_snd (l := js)]
  simpa only [List.map_map, Function.comp_def] using congrArg (List.map fun y => (y.1, y.2.2.2)) h

theorem report_distinct {t reg fs out} (c : Files t reg w fs out v) (hr : w.rules = r) (hd : w.types = D) (idx) :
    let cells := (R.reportFiles c hr hd idx).map fun x => (x.fileIndex, x.jobIndex)
    cells.Nodup ∧ ∀ z ∈ cells, idx ≤ z.1 := by
  induction c generalizing idx with
  | nil => simp [ReaderAt.reportFiles]
  | cons a tail ih =>
    obtain ⟨nd, bound⟩ := ih (a.code.extension.rules_eq.trans hr) (a.code.extension.types_eq.trans hd) (idx+1)
    simp only [ReaderAt.reportFiles, List.map_append, indices]
    constructor
    · apply List.nodup_append.mpr
      refine ⟨List.Pairwise.map (idx, ·) (fun _ _ ne eq => ne (congrArg Prod.snd eq)) List.nodup_range, nd, ?_⟩
      rintro i hi k hk rfl
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      exact Nat.lt_irrefl idx (bound _ hk)
    · intro i hi
      rcases List.mem_append.mp hi with h | h
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h; exact le_rfl
      · exact Nat.le_of_lt (bound _ h)

private theorem accepted (c : Code w js v) (hr : w.rules = r) (hd : w.types = D) (idx file j) :
    (R.reportCode c hr hd idx file j).all JobResult.accepted = (R.readings? c hr hd).isSome := by
  induction c generalizing j <;> simp [ReaderAt.reportCode, ReaderAt.readings?, pair, *]
  case defn ih => erw [ih hr hd]

theorem report_all {t reg fs out} (c : Files t reg w fs out v) (hr : w.rules = r) (hd : w.types = D) (idx) :
    (R.reportFiles c hr hd idx).all JobResult.accepted = (R.readFiles? c hr hd).isSome := by
  induction c generalizing idx with
  | nil => rfl
  | cons a _ ih =>
    simp only [ReaderAt.reportFiles, List.all_append, accepted, ih, ReaderAt.readFiles?, bind, pure]
    erw [pair]

end Silmaril.Logic.Lem.Reconstruction.Whole.Proofs
