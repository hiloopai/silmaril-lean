module

public import Silmaril.Logic.Lem.Reconstruction.Language.Run
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Soundness

/-! # Whole reconstruction and independent denotation of a realized source history -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration
variable {D : TypeModel} {I : Basis D} {t : Surface.Target} {a : Selection} {g u : Store}
    {w z : World} {hd : w.types = D} {f : Symbols g w} {b : Symbols u z}
    {js : List Job} {xs : Language.Trace t g js u} {c : Code w js z}

theorem Run.ready (h : Run I hd f b xs c) : Whole.Ready (alignment t I) (eraseCode c) :=
  (Proofs.run h).1

theorem Run.models (h : Run I hd f b xs c) :
    xs.Models I (f.read (w.runtimeAt hd)) (b.read (z.runtimeAt (c.extension.types_eq.trans hd)))
      (stated c.obligations) :=
  (Proofs.run h).2

theorem stated_map {v} (e : Extension w v) (qs : List (Obligation w)) :
    stated (qs.map (Obligation.map e)) = stated qs :=
  Proofs.stated_map e qs

variable {reg out : Registry} {fs : List Surface.File} {files : ChainTree a reg g fs out u}
    {code : Files a.target reg w fs out z}

/-- Apply to a single file over an existing import interface. Its
model leaves the truth of the file's typed goals open. -/
theorem FileTree.sound {src} (first : TypedFile a.target reg w src z)
    (x : FileTree a reg g src (outline first) u) (h : Run I hd f b x.trace first.code) :
    (∃ y : Whole.FileTree (profile a.target) a.target reg src (eraseFile first), y.Matches (alignment a.target I)) ∧
    x.Models I (f.read (w.runtimeAt hd)) (b.read (z.runtimeAt (first.code.extension.types_eq.trans hd)))
      (stated first.code.obligations) :=
  ⟨(Whole.file_ready_iff _).mp ⟨file_typed first, h.ready⟩, h.models⟩

theorem History.models (h : History I hd f b files code) :
    files.Models I (f.read (w.runtimeAt hd)) (b.read (z.runtimeAt (code.extension.types_eq.trans hd)))
      (stated code.obligations) :=
  (Proofs.history h).2

theorem History.append {v k ys endReg} {d : Symbols k v}
    {more : ChainTree a out u ys endReg k} {next : Files a.target out z ys endReg v}
    (h : History I hd f b files code) (e : History I (code.extension.types_eq.trans hd) b d more next) :
    History I hd f d (files.append more) (code.append next) :=
  Proofs.append h e

/-- Local transition evidence constructs matching Whole trees and a
model of the *chosen* source derivation with precisely the issued
obligations. In particular the conclusion does not assert their truth. -/
theorem Development.sound (x : Language.Development a reg g out u)
    (c : Files a.target reg w x.order out z) (h : History I hd f b x.files c) :
    (∃ y : Whole.BatchTree (profile a.target) a.target x.inputs (eraseBuild (x.lower c)),
      y.Matches (alignment a.target I)) ∧
    x.Models I (f.read (w.runtimeAt hd)) (b.read (z.runtimeAt (c.extension.types_eq.trans hd)))
      (stated (x.lower c).obligations) :=
  ⟨(Whole.build_ready_iff _).mp (Proofs.history h).1, h.models⟩

/-- A typed source tree with no such model cannot be refined by any
of the allowed realizations, even if a more permissive linker succeeds. -/
theorem FileTree.unrealizable {q src} (x : FileTree a reg g src q u)
    (no : ∀ A B ls, ¬ x.Models I A B ls) (c : Code w q.jobs z) :
    ¬ Run I hd f b x.trace c :=
  fun h => no _ _ _ h.models

end Silmaril.Logic.Lem.Reconstruction.Language
