module

public import Silmaril.Logic.Lem.Development.Source.Thms

/-! # Extending a linked Lem development -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development
open Core
open Elaboration (World Build Key DevelopmentWith)

variable {t : Surface.Target} {fs gs : List Surface.File} {reg : Elaboration.Registry}
  {u : World} (P : InstallPolicy) (C : Contract u.frag) (a : Build t reg u fs)
  (b : Build t a.exports a.world gs)

/-- Embed into the build that retains both batches of files, using the
same import contract and installation policy throughout. -/
def appendEmbedding : Embedding (linked a P C) (linked (a.append b) P C) :=
  let f := inclusion P b.files.extension (linked a P C).contract
  { f with
    laws := by rw [append_contract]; exact f.laws
    imports := by rw [append_contract]; exact f.imports }

/-- Semantic continuation of two adapted builds. One conservative
declaration embedding must account for *all* old claim lookups. The
relation alone makes no assertion about the order of the input files. -/
def Continues {r s : Elaboration.Rules} {I J : TypeModel}
    (d : DevelopmentWith r I fs) (next : DevelopmentWith s J gs) : Prop :=
  ∃ f : Embedding (adapted d) (adapted next), Function.Bijective f.reduct ∧
    ∀ k p, named d k = some p → named next k = some (p.map f.hom)

end Silmaril.Logic.Lem.Development
