module

public import Silmaril.Logic.Lem.Datatype.Source.Whole.Thms

public section
namespace Silmaril.Logic.Lem.Datatype.Source.Whole.Proofs
open Elaboration Reconstruction Reconstruction.Whole
variable {w v : World} {P : Adapter.Prepared} {r : Rules} {js : List Job}

private theorem install {s d pub} (f : Extension w v) (h : Adapter.Declaration P w.frame s d pub v.frame) :
    ∃ x : Reconstruction.Whole.Installation (Datatypes.contract P) f s d pub, Datatypes.law P x := by
  obtain ⟨l, node⟩ := d
  obtain ⟨ds, eq, _⟩ := h.2.2
  cases eq
  exact Datatypes.certificate f h

variable {E : Reconstruction.Whole.Profile}

theorem row_ready (A : Alignment E) (c : Code w js v) (hr : w.rules = some r) (i : Fin js.length)
    (g : Owns P r (js.get i)) : ∃ x, (row (eraseCode c) i).Matches (alignment P A) x := by
  induction c with
  | done => exact i.elim0
  | install inst ok rest ih =>
    cases i using Fin.cases with
    | zero => exact install inst.extension (g _ _ hr inst.justified)
    | succ i => exact ih (inst.extension.rules_eq.trans hr) i g
  | defn _ _ _ _ _ ih | claim _ _ ih =>
    cases i using Fin.cases with
    | zero => exact False.elim g
    | succ i => exact ih hr i g

theorem ready {t reg out fs} (A : Alignment E) (files : Files t reg w fs out v) (hr : w.rules = some r)
    (all : ∀ j ∈ files.jobs, Owns P r j) :
    ChainReady (alignment P A) (eraseFiles files) := by
  induction files with
  | nil => trivial
  | cons a tail ih =>
    refine ⟨fun i => row_ready A a.code hr i ?_, ih (a.code.extension.rules_eq.trans hr) ?_⟩
    · exact all _ (List.mem_append_left _ (List.get_mem _ i))
    · exact fun j h => all j (List.mem_append_right _ h)

theorem group {t} {j : Job} (h : isGroup j) : Owns P (P.rules t) j := by
  cases j with
  | install s d p =>
    cases d with
    | mk l node =>
      cases node <;> try contradiction
      exact owns (Adapter.governed P t _)
  | definition | claim => contradiction

end Silmaril.Logic.Lem.Datatype.Source.Whole.Proofs
