module

public import Silmaril.Logic.Lem.Elaboration.Defs

/-! # File dependencies and first-ready scheduling -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Scheduling

open Surface (File)

/-- All files have distinct valid names, fresh over the preceding registry.
Each direct request is supplied by the registry or the new batch. -/
structure Closed (seen : List String) (fs : List File) : Prop where
  named : none ∉ fs.map moduleName
  distinct : (fs.map moduleName).Nodup
  fresh : ∀ x ∈ seen, some x ∉ fs.map moduleName
  supplied : ∀ f ∈ fs, ∀ x ∈ dependencies f, x ∈ seen ∨ some x ∈ fs.map moduleName

/-- Orient each edge from the prerequisite file to its user. -/
def Edge (fs : List File) (a b : File) : Prop :=
  a ∈ fs ∧ b ∈ fs ∧ ∃ x, moduleName a = some x ∧ x ∈ dependencies b

/-- No nonempty path in the batch returns to its start. -/
def Acyclic (fs : List File) : Prop :=
  ∀ f, ¬Relation.TransGen (Edge fs) f f

/-- Remove the earliest file whose dependencies are in the preceding names. -/
inductive First (seen : List String) : List File → File → List File → Prop where
  | here {f fs} : dependencies f ⊆ seen → First seen (f :: fs) f fs
  | skip {g fs f rest} : ¬dependencies g ⊆ seen → First seen fs f rest →
      First seen (g :: fs) f (g :: rest)

/-- A topological order with the common linker's tie-breaking rule.
Interfaces, carrier tables and targets play no role in this judgment. -/
inductive Schedule : List String → List File → List File → Prop where
  | nil {seen} : Schedule seen [] []
  | cons {seen inputs f rest name order} : First seen inputs f rest →
      moduleName f = some name → name ∉ seen → Schedule (name :: seen) rest order →
      Schedule seen inputs (f :: order)

/-- File checking failed after a typed prefix of the prescribed order. -/
def FileError (t : Surface.Target) (reg : Registry) (w : World)
    (hooks : Hooks w.rules w.types) (order : List File) (err : Surface.Diagnostic) : Prop :=
  ∃ before f after, order = before ++ f :: after ∧
    ∃ imports v, ∃ (head : Files t reg w before imports v) (hr : Ready imports f),
      elaborateFileWith t imports v (hooks.forward head.extension) f hr = .error err

/-- Either a file failed or a completed chain has a runtime symbol
at the key of an unavailable signature. -/
def LinkError (t : Surface.Target) (reg : Registry) (w : World)
    (hooks : Hooks w.rules w.types) (order : List File) (err : Surface.Diagnostic) : Prop :=
  FileError t reg w hooks order err ∨
    ∃ out v, Nonempty (Files t reg w order out v) ∧ ∃ p ∈ out.unavailable, v.vacant p.1 = false

end Silmaril.Logic.Lem.Elaboration.Scheduling

namespace Silmaril.Logic.Lem.Elaboration

/-- Only change the input index. The schedule, symbols, code and claims stay fixed. -/
def Build.reindex {t reg w xs ys} (p : xs.Perm ys) (b : Build t reg w ys) : Build t reg w xs :=
  ⟨b.order, p.trans b.perm, b.exports, b.world, b.files⟩

end Silmaril.Logic.Lem.Elaboration
