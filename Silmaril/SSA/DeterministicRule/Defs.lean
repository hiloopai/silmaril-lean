module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaRules.Thms

/-!
# Neel Krishnaswami's *ssa-v2* — concurrent determinism rule (L3d)

Extension of the four judgements at revision 80df7eaef18731316a51ccf036a32b6eb662b033.
The premises of `Der.det` follow Krishnaswami's later `CDer.det` in
`lean/SSA/Conc/Rules.lean` at eecd29cc429be8559cd029a8b8d588ac55e7327a.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-deterministic-rule.md`.
-/

@[expose] public section

namespace SSA.DeterministicRule

open Nom SepAlg Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- Extend the pinned family at every premise, including those of `eq-effect` and `law`.
The auxiliary predicate `X` collects the premises of an ordinary rule. Every member must
have a subderivation. The flag of the choice equation is preserved by `det`. -/
inductive Der (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) : CJudg T 𝓔 → Prop
  | rule {X : CJudg T 𝓔 → Prop} {c : CRule} {j : CJudg T 𝓔} :
      CStep Sg 𝓔 Ax X c j → (∀ i, X i → Der Sg 𝓔 Ax i) → Der Sg 𝓔 Ax j
  | det {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      {r r' : CTm T Γ l .reg} {ε ε' : 𝓔.E Γ} :
      Der Sg 𝓔 Ax (.reg .part L r P ε) → 𝓔.pred .nb ε →
      Der Sg 𝓔 Ax (.reg .tot L r' P ε') → 𝓔.pred .det ε' → 𝓔.pred .nb ε' →
      Der Sg 𝓔 Ax (.eqReg b L (CTm.choice r r') r' P) → Der Sg 𝓔 Ax (.eqReg b L r r' P)

/-- All typings and the equations that exclude thread and lock laws. -/
def Inner {𝓔 : CEffAlg T} : CJudg T 𝓔 → Prop
  | .eqReg b _ _ _ _ | .eqLab b _ _ _ _ => b = false
  | .reg .. | .lab .. => True

/-- A denotation is sequential when it is the embedding of a model tree.
The tree may contain actions, ghost operations and loops. -/
def Sequential {Γ : Ctx S} {l : S.LTy} (r : CTm T Γ l .reg) : Prop :=
  ∀ γ : I.env Γ, ∃ a : I.T (I.lab l), r.den γ = Tree.thrF a

/-- The example jumps to the unit exit with no constraint on the exit part. -/
noncomputable def unitExit (T : ThrModel I) (Γ : Ctx S) : LTyR T.parts Γ (.arr .unit) :=
  .arr .unit .top Fx.one

/-- Give up the empty resource and jump to the unit exit. -/
def exhaleEmp (T : ThrModel I) (Γ : Ctx S) : CTm T Γ (.arr .unit) .reg :=
  .exhale .unit .emp (CTm.retUnit T _)

end SSA.DeterministicRule
