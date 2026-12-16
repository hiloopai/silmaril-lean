module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.GhostLaws.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Ref.Beta.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/GhostLaws.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy}

/-- `havoc Q; r` -/
def RTm.havoc (Q : Assn I♭ Γ) (r : RTm I♭ Γ l .reg) : RTm I♭ Γ l .reg :=
  .exhale .unit Q.wk (.inhale .unit Q.wk.wk r.wk.wk)

/-- The tree of a havoc. -/
noncomputable def Model.havocT (I : Model 𝔸 S W) (𝓠 : Fam 𝔸 (I.ty .unit) W) : I.T (I.ty .unit) :=
  Tree.bind (I.exhale .unit 𝓠) fun _ => I.inhale .unit 𝓠

/-! ### Prefixes as terms

A prefix that returns a value of type `A` is a region in the stoup `(x : A) ⇒ −`: it jumps to
the one label.  So the trees of the prefixes are denotations, and are supported by the names
of the environment. -/

/-- `k(v)`, for the one label `k` of the stoup. -/
abbrev RTm.exit {A : S.Ty} (v : Tm S .pure Γ A) : RTm I♭ Γ (.arr A) .reg := .app .stoup v

end Ref

end SSA.Interpreted
