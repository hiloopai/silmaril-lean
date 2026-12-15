module

public import Silmaril.SSA.Krishnaswami.Lab.Eqv.Thms
public import Silmaril.SSA.Krishnaswami.Lab.SemSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/Sound.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# λ_lab: soundness (proofs.md §6.9(a))

Equal values denote the same map of `V`, and equal label terms or regions denote the same
computation, in every indexed Elgot Freyd category and every interpretation.

The notes derive this from the translation `D` and soundness of λ_iter.  Here it is proved
directly from the laws of an indexed Elgot Freyd category: each `fix` rule is the iteration law
of the same name, read with the stoup as the result.
-/

@[expose] public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [-simp] MonoidalCategory.comp_whiskerRight MonoidalCategory.whisker_assoc

attribute [local simp] comp_lift_assoc comp_toUnit whisker_exchange whisker_exchange_assoc
  whiskerRight_comp_whiskerRight whiskerRight_comp_whiskerRight_assoc

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} (I : Interp S K)

/-- What it means for a denotation to be a pure computation. -/
@[reducible]
def IsPureSem {X l : V} : (P : S.CTy) → I.LSem X l P → Prop
  | .lab _, t => ∃ w, t = K.pure w
  | .reg, r => ∃ w, r = K.pure w

end Interp

end SSA
