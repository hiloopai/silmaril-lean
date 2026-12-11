module

public import Silmaril.Logic.Lem.Indreln.Source.Sized.Batch
public import Silmaril.Logic.Lem.Elaboration.World.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Sized.Batch

/-! # Install a whole sized group under one policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Sized
open Core
open Elaboration (Frame Scope World Rules Publication)

variable {D : TypeModel} {L : Dialect D} {t : Surface.Target} {w : World}
  {s : Scope} {d : Surface.Decl} {pub : Publication} (b : Batch L t w s d pub)

namespace Batch

theorem specifies_iff (on : w.rules.isSome) (Y : @Model w.types b.header.fragment) :
    b.Specifies Y ↔ Y = b.table :=
  ⟨fun h => Proofs.unique b h (b.specifies on), fun eq => eq.symm ▸ b.specifies on⟩

/-- The designated reference is the least model. The implementation
interprets the nonrecursive Core definitions. -/
noncomputable def package : Elaboration.Primitives w where
  frag := b.header.fragment
  symbolEq := b.header.symbolEq
  families := b.families
  names _ := none
  fresh _ _ h := nomatch h
  unique _ _ _ h := nomatch h
  reference := b.table
  implementation := letI := w.types; b.family.definitions.model (Compile.model w.runtime)
  correct := b.family.compiled w.runtime b.mono
  abstractModel := fun [_] => b.family.definitions.model (Compile.model w.model)

theorem installed (i : Fin b.ms.length) :
    (w.install b.package).familyAt (b.key i) = some ((b.header.family i).map Hom.right) :=
  World.install_family b.package (b.fresh i).2 (Proofs.lookup b i)

end Batch

/-- Equality of both frames includes the carrier interpretation, the
preceding symbols and the complete published family table. -/
structure Evidence (L : Dialect D) (t : Surface.Target) (before after : Frame)
    (s : Scope) (d : Surface.Decl) (p : Publication) where
  prev : World
  enabled : prev.rules.isSome
  same : prev.frame = before
  batch : Batch L t prev s d p
  output : (prev.install batch.package).frame = after

def policy (L : Dialect D) (t : Surface.Target) : Rules where
  target := t
  declaration u s d p v := Nonempty (Evidence L t u v s d p)

variable {r : Rules}

noncomputable def Batch.install (inc : (policy L t).Included r) (on : w.rules = some r) :
    Elaboration.Installation w s d pub where
  world := w.install b.package
  extension := .install w b.package (by simp [on])
  justified := ⟨r, on, inc.2.2.1 _ _ _ _ _ ⟨w, by simp [on], rfl, b, rfl⟩⟩

abbrev Supply (L : Dialect D) (t : Surface.Target) (r : Rules) :=
  (w : World) → w.rules = some r → w.types = D → (s : Scope) → (d : Surface.Decl) →
    (pub : Publication) → Source.Reader w s.visible → Option (Batch L t w s d pub)

noncomputable def hooks (inc : (policy L t).Included r) (supply : Supply L t r) :
    Elaboration.Hooks (some r) D where
  plan := plan
  install w on ht s d pub go :=
    (supply w on ht s d pub go).map fun b => .ok (b.install inc on)

end Silmaril.Logic.Lem.Indreln.Source.Sized
