module

public import Silmaril.SSA.Krishnaswami.Ref.Beta.Thms
public import Silmaril.SSA.Krishnaswami.Run.Prefix.Thms
public import Silmaril.SSA.Krishnaswami.Ghost.Comm.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/GhostLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The laws of the ghost operations (note 4.8; lab-assertions-theory.md 5.3)

Each law compares two regions that are a prefix followed by the same continuation.  By
`Machine.Agree.prefix` it is enough that the two prefixes have the same `out` from each state
`h · g` with `h` in the precondition.

`RTm.havoc Q r` is `havoc Q; r`: an exhale of `Q` and then an inhale of `Q`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy}

/-- The one-point set is a nominal set.  This is the instance at the type `1`. -/
instance : Nominal 𝔸 PUnit.{1} := Nominal.discrete 𝔸 PUnit

/-- `havoc Q; r` -/
def RTm.havoc (Q : Assn I Γ) (r : RTm I Γ l .reg) : RTm I Γ l .reg :=
  .exhale .unit Q.wk (.inhale .unit Q.wk.wk r.wk.wk)

/-- The tree of a havoc. -/
noncomputable def Model.havocT (I : Model 𝔸 S W) (𝓠 : Fam 𝔸 (I.ty .unit) W) : I.T (I.ty .unit) :=
  Tree.bind (I.exhale .unit 𝓠) fun _ => I.inhale .unit 𝓠

/-! ### Prefixes as terms

A prefix that returns a value of type `A` is a region in the stoup `(x : A) ⇒ −`: it jumps to
the one label.  So the trees of the prefixes are denotations, and are supported by the names
of the environment. -/

/-- `k(v)`, for the one label `k` of the stoup. -/
abbrev RTm.exit {A : S.Ty} (v : Tm S .pure Γ A) : RTm I Γ (.arr A) .reg := .app .stoup v

end Ref

end SSA
