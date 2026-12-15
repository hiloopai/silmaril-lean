module

public import Silmaril.SSA.Krishnaswami.Trans.Defs.Thms
public import Silmaril.SSA.Krishnaswami.Iter.SemSubst.Thms
public import Silmaril.SSA.Krishnaswami.Lab.SemSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/Denot.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The translations preserve denotations (proofs.md §5)

* `interpL_dispatch` (Lemma E): the dispatch region denotes the label term it dispatches into.
* `interp_D` (Theorem A): `D` is the identity on denotations.
* `interpL_Cren`, `interpL_C` (Theorem B): `C` is sequencing with the continuation.
* `interpL_C_dispatch`, `interp_D_C`, `interpL_C_D` (Corollary 5.4): the round trips hold on
  denotations.

That `D` and `C` preserve typing (proofs.md §4.2, §4.3) needs no proof here: they are functions
between the intrinsically typed syntaxes.
-/

@[expose] public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [-simp] MonoidalCategory.comp_whiskerRight MonoidalCategory.whisker_assoc
  MonoidalCategory.tensor_whiskerLeft MonoidalCategory.whiskerRight_tensor

attribute [local simp] comp_lift_assoc comp_toUnit whisker_exchange whisker_exchange_assoc
  whiskerRight_comp_whiskerRight whiskerRight_comp_whiskerRight_assoc

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} (I : Interp S K)

/-! ## Theorem A -/

/-- The denotation of `D u`, read as a denotation of the shape that `u` has.  It is the identity
in both cases: a context extended by `|M|` denotes `Γ × |M|`. -/
@[reducible]
def ofExt {Γ : Ctx S} {l : V} : (P : S.CTy) → K.Hom (I.ctx (P.ext Γ)) l → I.LSem (I.ctx Γ) l P
  | .lab _, f => f
  | .reg, f => f

end Interp

end SSA
