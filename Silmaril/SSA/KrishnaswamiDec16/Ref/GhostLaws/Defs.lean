module

public import Silmaril.SSA.Krishnaswami.Ref.GhostLaws.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Beta.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/GhostLaws.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S} {l : S.LTy}

/-- `havoc Q; r` -/
def RTmD16.havoc (Q : AssnD16 I Γ) (r : RTmD16 I Γ l .reg) : RTmD16 I Γ l .reg :=
  .exhale .unit Q.wk (.inhale .unit Q.wk.wk r.wk.wk)

/-- The tree of a havoc. -/
noncomputable def ModelD16.havocT (I : ModelD16 𝔸 S W) (𝓠 : Fam 𝔸 (I.ty .unit) W) : I.T (I.ty .unit) :=
  Tree.bind (I.exhale .unit 𝓠) fun _ => I.inhale .unit 𝓠

/-! ### Prefixes as terms

A prefix that returns a value of type `A` is a region in the stoup `(x : A) ⇒ −`: it jumps to
the one label.  So the trees of the prefixes are denotations, and are supported by the names
of the environment. -/

/-- `k(v)`, for the one label `k` of the stoup. -/
abbrev RTmD16.exit {A : S.Ty} (v : Tm S .pure Γ A) : RTmD16 I Γ (.arr A) .reg := .app .stoup v

end Ref

end SSA
