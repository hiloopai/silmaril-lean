module

public import Silmaril.SSA.KrishnaswamiRunOrder.Compatibility.Derivations.Thms

/-!
# Ghost observations before the first loop backedge

Silmaril's test for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/ghost.md`,
case (b), at `aec6fb553e800aebde68380dab7b86ef6da49fba`.
See `docs/ssa/ssa-v2/comparisons/loop-retraction.md`.
-/

@[expose] public section

namespace SSA.LoopRetraction.Observation

open Designated Designated.Ref SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}

/-- Regions have no argument. Labels receive the actual entry. -/
abbrev Arg (I : Interpretation A B W) : S.CTy → Type
  | .reg => Unit
  | .lab k => I.lab k

/-- Follow abstraction, application, the first loop body and observation.
The observed part `p` and local frame `f` must fit inside the input.
The continuation must work for *every* replacement for `p` in the same
fiber that fits `f`. Other constructors end the test. -/
def Admits : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} →
    CTm T Γ ξ l P → I.env Γ → Arg I P → W → Prop
  | _, _, _, _, .lam r, γ, a, w => Admits r (γ, a) () w
  | _, _, _, _, .app t v, γ, _, w => Admits t γ (I.val v.lg γ) w
  | _, _, _, _, .fix _ t, γ, a, w => Admits t γ a w
  | _, _, _, _, .observe _ P r, γ, _, w =>
      ∃ a p f v g, p ∈ P.sat (γ, a) ∧ Join p f v ∧ Join v g w ∧
        ∀ p' ∈ P.sat (γ, a), ∀ v', Join p' f v' → Admits r (γ, a) () v'
  | _, _, _, _, _, _, _, _ => True

variable {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {E : CEffAlg T}

def RegBound (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ w, w ∈ P.sat γ → Admits r γ () w.1.1

def LabBound (t : CTm T Γ ξ l (.lab k)) (M : LTyR T.parts Γ k) : Prop :=
  ∀ γ a w, w ∈ M.at γ a → Admits t γ a w.1.1

/-- Test either typing and both endpoints of either equation. -/
def Bound : CJudg T E → Prop
  | .reg _ _ r P _ => RegBound r P
  | .lab _ _ t M => LabBound t M
  | .eqReg _ _ r s P => RegBound r P ∧ RegBound s P
  | .eqLab _ _ t u M => LabBound t M ∧ LabBound u M

end SSA.LoopRetraction.Observation
