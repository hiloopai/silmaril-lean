module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Readings

/-! # Report each attempted site, including those after a decline -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole
open Elaboration

/-- Zero-based positions within the dependency order and the current
file. The job keeps its lexical scope, even for repeated source names. -/
structure JobResult where
  fileIndex : Nat
  filename : String
  jobIndex : Nat
  job : Job
  accepted : Bool

/-- Outer declaration span for an installation, expression span otherwise. -/
def JobResult.span (x : JobResult) : Surface.Span :=
  match x.job with
  | .install _ d _ => d.span
  | .definition _ _ _ e | .claim _ _ _ e => e.span

namespace ReaderAt
variable {P : Profile} {A : Alignment P} {r : Option Rules} {D : Core.TypeModel} (R : ReaderAt A r D)

/-- Test each job in its own world, without retaining expression trees
or rerunning the linker. Declines do not change the issued history. -/
def reportCode {w js v} (c : Code w js v) (hr : w.rules = r) (hd : w.types = D)
    (idx : Nat) (file : String) (j := 0) : List JobResult :=
  match c with
  | .done _ => []
  | .install (s := s) (d := d) (p := p) i _ tail =>
    ⟨idx, file, j, .install s d p, (R.install hr hd i).isSome⟩ ::
      reportCode tail (i.extension.rules_eq.trans hr) (i.extension.types_eq.trans hd) idx file (j+1)
  | .defn (k := k) (ns := ns) (spec := spec) (e := e) sig t _ _ tail =>
    let ok := (R.saved? hr hd (Saved.definition ns e sig t.term.erase) t.term rfl).isSome
    ⟨idx, file, j, .definition k ns spec e, ok⟩ :: reportCode tail hr hd idx file (j+1)
  | .claim (k := k) (ns := ns) (kind := kind) (e := e) t tail =>
    ⟨idx, file, j, .claim k ns kind e, (R.matrix? hr hd e t).isSome⟩ ::
      reportCode tail hr hd idx file (j+1)

def reportFiles {t reg w fs out v} (c : Files t reg w fs out v) (hr : w.rules = r) (hd : w.types = D)
    (idx := 0) : List JobResult :=
  match c with
  | .nil .. => []
  | .cons (f := f) a tail =>
    R.reportCode a.code hr hd idx f.filename ++
      reportFiles tail (a.code.extension.rules_eq.trans hr) (a.code.extension.types_eq.trans hd) (idx+1)

def report {t reg w fs} (b : Build t reg w fs) (hr : w.rules = r) (hd : w.types = D) : List JobResult :=
  R.reportFiles b.files hr hd

end ReaderAt
end Silmaril.Logic.Lem.Reconstruction.Whole
