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
