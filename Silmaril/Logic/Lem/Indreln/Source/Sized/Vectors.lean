module

public import Silmaril.Logic.Lem.Indreln.Source.Sized.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Thms

/-! # Open vector operands at the relation's own length assignment -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Sized
open Core Reconstruction.Expression
open Numeric.Source.Meaning (Vectors)

/-- Ordinary applications, binders and earlier names plus the existing
positional semantics of vector literals, indexing, slicing and bits. -/
def vectors (T : TypeModel) : Dialect (Numeric.Vector.types T) := fun names ν =>
  ⟨fun _ _ ps => Vectors names ν ps, fun _ ht _ _ δ => Read.Mixed.onTypes ht.symm (Vectors.value T δ)⟩

variable {T : TypeModel} {w : Elaboration.World} {ns : Elaboration.Namespace}
  {ms : List Surface.Relation} (b : Headers ns ms) (ht : w.types = Numeric.Vector.types T)
  (inc : @Pattern.Includes (Numeric.Vector.types T) _ _ (w.runtimeAt ht) (Numeric.Vector.model T))

theorem vectors_realize (v : b.Index) (δ : TyEnv b.params.types.length)
    (ok : Condition (b.forms (vectors T) w v) w.frag) :
    letI := Numeric.Vector.types T
    @Realizes _ _ w.types _ w.runtime δ (Vectors.code inc.hom) ok
      ((vectors T b.params.sizes v.val).value w.frame ht ns b.params.types δ) :=
  Read.Mixed.realizes_onTypes ht rfl (Vectors.realizes inc δ ok)

end Silmaril.Logic.Lem.Indreln.Source.Sized
