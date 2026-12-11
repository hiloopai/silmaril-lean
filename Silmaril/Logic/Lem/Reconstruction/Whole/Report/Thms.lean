module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Checked
public import Silmaril.Logic.Lem.Reconstruction.Whole.Report.Defs
import Silmaril.Proofs.Logic.Lem.Reconstruction.Whole.Report

/-! # Decline reports cover the same jobs as the complete reader -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole.ReaderAt
open Elaboration
variable {P : Profile} {A : Alignment P} {r : Option Rules} {D : Core.TypeModel} (R : ReaderAt A r D)
    {w v : World} {js : List Job} {t : Surface.Target} {reg : Registry} {fs : List Surface.File}

theorem reportCode_positions (c : Code w js v) (hr : w.rules = r) (hd : w.types = D) (idx file j) :
    (R.reportCode c hr hd idx file j).map (fun x => (x.fileIndex, x.filename, x.job, x.jobIndex)) =
      (js.zipIdx j).map (fun x => (idx, file, x)) :=
  Proofs.positions R c hr hd idx file j

theorem report_jobs (b : Build t reg w fs) (hr : w.rules = r) (hd : w.types = D) :
    (R.report b hr hd).map JobResult.job = b.files.jobs :=
  Proofs.report_jobs R b.files hr hd 0

/-- Even if names or spans coincide and several readers accept one job,
every pair of file and job indices occurs at most once. -/
theorem report_nodup (b : Build t reg w fs) (hr : w.rules = r) (hd : w.types = D) :
    ((R.report b hr hd).map (fun x => (x.fileIndex, x.jobIndex))).Nodup :=
  (Proofs.report_distinct R b.files hr hd 0).1

/-- A kernel proof about this report suffices for `ReaderAt.certificate`.
A compiled diagnostic run alone is a finite observation. -/
theorem report_all (b : Build t reg w fs) (hr : w.rules = r) (hd : w.types = D) :
    (R.report b hr hd).all JobResult.accepted = (R.files? b.files hr hd).isSome :=
  (Proofs.report_all R b.files hr hd 0).trans (R.readFiles_isSome b.files hr hd)

end Silmaril.Logic.Lem.Reconstruction.Whole.ReaderAt
