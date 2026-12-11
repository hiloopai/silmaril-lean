module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Source
import Silmaril.Proofs.Logic.Lem.Reconstruction.Expression.Files

/-! # Exact erasure of a checked file and a linked chain -/

public section
namespace Silmaril.Logic.Lem.Reconstruction
open Elaboration

theorem File.Typed.source {w v t reg f} {a : File w v} (h : a.Typed t reg f) : a.source? = some f :=
  Expression.Proofs.file_origin h.layout

/-- Source identity includes the entire file, even inactive declarations,
physical spans, comments in the source string and the filename. -/
theorem File.Typed.source_unique {w v t u reg reg' f g} {a : File w v}
    (h : a.Typed t reg f) (k : a.Typed u reg' g) : f = g :=
  Option.some.inj (h.source.symm.trans k.source)

theorem source_eraseFile {w v t reg f} (a : TypedFile t reg w f v) : (eraseFile a).source? = some f :=
  (file_typed a).source

theorem Chain.sources {t reg w fs out v} (c : Chain reg w fs out v) (h : c.Typed t) :
    c.sources? = some fs := Expression.Proofs.chain_origin c h

theorem sources_eraseFiles {t reg w fs out v} (chain : Files t reg w fs out v) :
    (eraseFiles chain).sources? = some fs := (eraseFiles chain).sources (files_typed chain)

/-- Linking changes order. The order given to the scheduler can be a
different permutation of this exact list. -/
theorem Batch.sources {t reg w fs} (b : Batch reg w) (h : b.Typed t fs) :
    b.chain.sources? = some b.order ∧ fs.Perm b.order := ⟨b.chain.sources h.2, h.1⟩

theorem sources_eraseBuild {t reg w fs} (d : Build t reg w fs) :
    (eraseBuild d).chain.sources? = some d.order ∧ fs.Perm d.order :=
  (eraseBuild d).sources (build_typed d)

end Silmaril.Logic.Lem.Reconstruction
