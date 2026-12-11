module

public import Silmaril.Logic.Lem.Reconstruction.Language.Run

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Proofs
open Core Elaboration
variable {D : TypeModel} {I : Basis D} {t : Surface.Target} {a : Selection} {g u : Store}
    {w z : World} {hd : w.types = D} {f : Symbols g w} {b : Symbols u z}
    {js : List Job} {xs : Language.Trace t g js u} {c : Code w js z}

theorem run (h : Run I hd f b xs c) :
    Whole.Ready (alignment t I) (eraseCode c) ∧
    xs.Models I (f.read (w.runtimeAt hd)) (b.read (z.runtimeAt (c.extension.types_eq.trans hd)))
      (stated c.obligations) := by
  induction h with
  | done => exact ⟨fun i => i.elim0, rfl, rfl⟩
  | step h _ ih => exact ⟨h.ready ih.1, _, _, h.means, ih.2, h.statements⟩

theorem stated_map {v} (e : Extension w v) (qs : List (Obligation w)) :
    stated (qs.map (Obligation.map e)) = stated qs := by
  unfold stated
  rw [List.map_map]; rfl

variable {reg out : Registry} {fs : List Surface.File} {files : ChainTree a reg g fs out u}
    {code : Files a.target reg w fs out z}

theorem history (h : History I hd f b files code) :
    Whole.ChainReady (alignment a.target I) (eraseFiles code) ∧
    files.Models I (f.read (w.runtimeAt hd)) (b.read (z.runtimeAt (code.extension.types_eq.trans hd)))
      (stated code.obligations) := by
  induction h with
  | nil => exact ⟨trivial, rfl, rfl⟩
  | cons _ step _ ih =>
    obtain ⟨ready, first⟩ := run step
    refine ⟨⟨ready, ih.1⟩, _, _, _, first, ih.2, ?_⟩
    rw [Files.obligations]
    unfold stated
    rw [List.map_append, List.map_map]; rfl

theorem append {v k ys endReg} {d : Symbols k v}
    {more : ChainTree a out u ys endReg k} {next : Files a.target out z ys endReg v}
    (h : History I hd f b files code) (e : History I (code.extension.types_eq.trans hd) b d more next) :
    History I hd f d (files.append more) (code.append next) := by
  induction h with
  | nil => exact e
  | cons same step _ ih => exact .cons same step (ih e)

end Silmaril.Logic.Lem.Reconstruction.Language.Proofs
