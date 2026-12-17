module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqLaw.Thms
public import Silmaril.SSA.RunEffectStarts.Thms

/-!
# A local region with both fitting and non-fitting inputs

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §10.7, P6,
at `f103e7f4d8610c940e6caaf04c34d377ca9d05e1`.
See the [attribution](../../../NOTICES/KrishnaswamiSSA/README.md)
and [guide](../../../docs/ssa/ssa-v2/comparisons/fitting-local-total.md).
The guarded program and the proofs in this topic are independent additions.
-/

@[expose] public section

namespace SSA.FittingEnds

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}

/-- Every iteration takes the back edge. No primitive or thread former occurs. -/
noncomputable def spin (T : ThrModel I.toInterpretation N) (Γ : Ctx S) (ξ : Comp Γ) :
    CTm T Γ ξ (.arr .unit) .reg :=
  .app (.fix .stoup (.snd .stoup)) .unit

end SSA.FittingEnds

namespace SSA.FittingEnds.Counter

open Nom SepAlg Designated Designated.Ref Designated.SC Designated.SC.Std RunEffects.Starts
open scoped ProdAlg

noncomputable section

variable {A : Type} [DecidableEq A] [Infinite A]

/-- The extra computational input is a binary tag. -/
abbrev Γ : Ctx SSA.Std.sigD16 := .sum .unit .unit :: context
abbrev ξ : Comp Γ := .c (.c (.c (.c .nil)))

/-- The left tag is allowed only on aliasing inputs. -/
def guard : CAssn (thr A) Γ :=
  (Assn.eq (.var (.s (.s .z))) (.var (.s (.s (.s .z))))).or
    (Assn.eq (.var .z) (.inr .unit))

/-- One owned location and a whole unheld lock protecting one location. -/
def resource : FmlIn (thr A) Γ := (ownsWithLock (A := A)).wk

/-- The exact fork-first child entry when pre- and post-formulas coincide. -/
def pre : CAssn (thr A) Γ :=
  ((Designated.Ref.obsA (thr A) Γ (resource (A := A)).lv ∅).star resource.assn).and guard

/-- The exact fork-first child exit. It retains the resources and obligation. -/
def exitTy : LTyR (thr A).parts Γ (.arr .unit) :=
  .arr .unit ((Designated.Ref.obsA (thr A) (.unit :: Γ) (resource (A := A)).lv ∅).star
    resource.wk.assn) .one

/-- Diverge on the left tag, return on the right. The program uses no primitives. -/
def term : CTm (thr A) Γ ξ (.arr .unit) .reg :=
  .case (.var .z) (spin (thr A) _ _) (.app .stoup .unit)

end

end SSA.FittingEnds.Counter
