module

public import Silmaril.Prelude.ValueFamily.Slots
public import Silmaril.Prelude.CReflect.Projection
import Silmaril.Prelude.CReflect.Thms

/-! # Use a tag with an existing default or explicit layout binding -/

@[expose] public section
namespace Silmaril.ValueFamily.SlotMap

open CReflect (Binding Projection Provider)
variable {Fam : Type _} (F : Fam) [Family.{_,0,0} F] [Labels F] [Ordered F]
  {ι T : Type} {sh : CReflect.Shape} {tree : LayoutTree.Tree ι} {p : CReflect.Profile}
  (b : Binding sh tree)

/-- Query payload placement without claiming that the arm is active. -/
abbrev variant? [SlotMap F sh.variants] (t : Tag F) : Option (Projection ι) :=
  b.variant? (index F sh.variants t)

variable (v : sh.variants.Index) [SlotMap F (sh.fields v)]

abbrev field (t : Tag F) : Projection ι := b.field v (index F (sh.fields v) t)

theorem field_fits (t : Tag F) : (field F b v t).Fits tree.layout :=
  b.field_fits v (index F (sh.fields v) t)

def provider (r : b.Providers p) (t : Tag F) : Provider (El F t) ι p :=
  atTag F (sh.fields v) (H := fun X => Provider X ι p) (b.fieldProvider r v) t

private theorem cast_matches {X Y : Type} (e : X = Y) (r : Provider X ι p) {node : LayoutTree.Tree ι}
    (h : r.matches node) : (e ▸ r : Provider Y ι p).matches node := by cases e; exact h

theorem provider_matches (r : b.Providers p) (h : b.agrees T r) (t : Tag F) :
    (provider F b v r t).matches (field F b v t).node :=
  cast_matches (SlotMap.type_eq t).symm _ (b.field_matches r h v (index F (sh.fields v) t))

end Silmaril.ValueFamily.SlotMap
