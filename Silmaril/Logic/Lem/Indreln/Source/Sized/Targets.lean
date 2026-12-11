module

public import Silmaril.Logic.Lem.Indreln.Source.Sized.Thms
public import Silmaril.Logic.Lem.Indreln.Positive.Compile.Targets

/-! # The two induced target interpretations at each admitted assignment -/

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Sized.Family
open Core
open Elaboration (World Namespace)

variable {D : TypeModel} {L : Dialect D} {w : World} {ns : Namespace} {ms : List Surface.Relation}
  {rs : List Surface.Rule} {T : TypeModel} (f : Family L w ns ms rs) (M : @Model T w.frag)
  (h : f.Admitted M) (v : f.header.Index) (i : Fin ms.length) (δ : TyEnv f.header.params.types.length)

/-- Ground HOL4 definitions, allocated separately from the earlier
globals at each use, read back as the entire curried predicate. -/
theorem hol4 (V : HOL4.FromLem.Family.Vocabulary f.header.params.types.length) :
    HOL4.FromLem.Family.read V (Indreln.Positive.Compile.declaration (f.group v).clauses i)
      (memberNames ms i) (Indreln.Compile.model M) δ = f.header.observe (f.model M h) v i δ := by
  rw [Headers.read]
  exact Indreln.Positive.Compile.hol4_value M δ _ (h v δ) i V _

/-- A single Isabelle table can also interpret the whole, possibly
infinite, typed definition batch. -/
theorem isabelle :
    (ToIsabelle.decodeTable (ToIsabelle.extend f.definitions
      (ToIsabelle.encodeTable (Indreln.Compile.model M)))).reduct Hom.right = f.model M h := by
  rw [ToIsabelle.decode_extend, ToIsabelle.decodeTable_encodeTable]
  exact f.compiled M h

theorem isabelle_at :
    ToIsabelle.value (ToIsabelle.encodeTable (Indreln.Compile.model M))
      (Indreln.Positive.Compile.declaration (f.group v).clauses i) δ =
        ToIsabelle.nativeEquiv T δ _ (f.header.observe (f.model M h) v i δ) := by
  rw [Headers.read]
  exact Indreln.Positive.Compile.isabelle_value M δ _ (h v δ) i

end Silmaril.Logic.Lem.Indreln.Source.Sized.Family
