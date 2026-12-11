module

public import Silmaril.Logic.Lem.Indreln.Source.Qualified.Unary.Thms
public import Silmaril.Logic.Lem.Indreln.Positive.Compile.Targets

/-! # Pointwise comparison of qualified relations in the induced models -/

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Qualified.Family
open Core
variable {T : TypeModel} {w : Elaboration.World} {ns : Elaboration.Namespace} {c : Context w}
  {ms : List Surface.Relation} {rs : List Surface.Rule} (f : Family w c ns ms rs) (M : @Model T w.frag)
  (v : f.header.Index) (δ : TyEnv f.header.params.types.length) (ds : f.header.Dictionaries (T := T) v δ)
  (h : Monotone (Indreln.Positive.consequencesAt M δ ds (f.group v).clauses)) (i : Fin ms.length)

theorem hol4 (V : HOL4.FromLem.Family.Vocabulary f.header.params.types.length) :
    Curried.uncurry δ _ _ (HOL4.FromLem.Family.read V (f.term v i) (memberNames ms i) (Compile.model M) δ) ds =
      characteristic (Indreln.Positive.denotesAt M δ ds (f.group v).clauses h) i := by
  rw [HOL4.FromLem.Family.read_eq]
  exact Indreln.Positive.Compile.valueAt _ M δ ds i h

theorem isabelle_at :
    Curried.uncurry δ _ _ ((ToIsabelle.nativeEquiv T δ _).symm
      (ToIsabelle.value (ToIsabelle.encodeTable (Compile.model M)) (f.term v i) δ)) ds =
      characteristic (Indreln.Positive.denotesAt M δ ds (f.group v).clauses h) i := by
  rw [ToIsabelle.value_eq, ToIsabelle.decodeTable_encodeTable, Equiv.symm_apply_apply]
  exact Indreln.Positive.Compile.valueAt _ M δ ds i h

theorem isabelle (mono : f.Admitted M) :
    (ToIsabelle.decodeTable (ToIsabelle.extend f.definitions
      (ToIsabelle.encodeTable (Compile.model M)))).reduct Hom.right = f.model M mono := by
  rw [ToIsabelle.decode_extend, ToIsabelle.decodeTable_encodeTable]
  exact f.compiled M mono

end Silmaril.Logic.Lem.Indreln.Source.Qualified.Family

namespace Silmaril.Logic.Lem.Indreln.Source.Qualified.Unary.Guard
open Core
variable {w : Elaboration.World} {c : Context w} {ns : Elaboration.Namespace} {m : Surface.Relation}
  {b : Domain c ns m} {r : Row} (u : Guard b r) {T : TypeModel} (M : @Model T w.frag)
  (data : M.reduct w.data = Data.model) (lists : M.reduct w.lists = Lists.model)
  (v : b.header.Index) (δ : TyEnv b.base.params.types.length) (ds : b.header.Dictionaries (T := T) v δ)

include data lists

/-- Both targets implement the visible method at the same assignment
and dictionary, including lengths with no ground instance. -/
theorem hol4 (V : HOL4.FromLem.Family.Vocabulary b.base.params.types.length) :
    Curried.uncurry δ _ _ (HOL4.FromLem.Family.read V (u.family.term v 0) m.name.val (Compile.model M) δ) ds =
      u.method v M δ ds := by
  erw [HOL4.FromLem.Family.read_eq, ← u.family.readCompiled M v δ ds]
  exact u.value M data lists v δ ds

theorem isabelle :
    Curried.uncurry δ _ _ ((ToIsabelle.nativeEquiv T δ _).symm
      (ToIsabelle.value (ToIsabelle.encodeTable (Compile.model M)) (u.family.term v 0) δ)) ds =
      u.method v M δ ds := by
  erw [ToIsabelle.value_eq, ToIsabelle.decodeTable_encodeTable, Equiv.symm_apply_apply, ← u.family.readCompiled M v δ ds]
  exact u.value M data lists v δ ds

end Silmaril.Logic.Lem.Indreln.Source.Qualified.Unary.Guard
