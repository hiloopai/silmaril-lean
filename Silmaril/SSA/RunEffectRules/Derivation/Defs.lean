module

public import Silmaril.SSA.RunJudgments.Sequence.Defs
public import Silmaril.SSA.RunJudgments.Iteration.Defs
public import Silmaril.SSA.RunCong.Choice.Defs
public import Silmaril.SSA.RunCong.Interface.Defs
public import Silmaril.SSA.RunCong.ThreadLaws.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaRules.Thms
public import Silmaril.SSA.Refinement.NoFault.Domain.Defs

/-! The four judgments of Neel Krishnaswami's *ssa-v2* calculus with
the effects of §7.1 and equality of pools valid on runs. -/

@[expose] public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k j : S.LTy} {𝓔 : CEffAlg T}

/-- Both equality flags denote pool equality. Partial typings use validity on
runs and total typings retain the original total safety relation. -/
def Meaning : CJudg T 𝓔 → Prop
  | .reg μ L r P ε => Reserved.Reg μ L r P (𝓔.fx ε)
  | .lab μ L t N => Reserved.Lab μ L t N
  | .eqReg _ L r r' P => PoolRelRuns.Reg L r r' P
  | .eqLab _ L t t' N => PoolRelRuns.Lab L t t' N

/-- Only a deterministic promise needs the additional tree law.
A read-only stoup prefix already gives a stronger comparison. -/
def RegionSeq (r : CTm T Γ ξ l .reg) (δ : Fx) : Prop :=
  match r with
  | .slet t s => δ.ro ∨ (δ.det → ∀ γ, Binds T .det (s.den γ) (t.den γ))
  | .op f v s => δ.ro ∨ (δ.det → ∀ γ,
      Binds T .det (Tree.thrF (I.act f (I.val v.lg γ))) (fun x => s.den (γ,x)))
  | .observe B U s => δ.ro ∨ (δ.det → ∀ γ,
      Binds T .det (Tree.thrF (I.observe B (U.fam γ))) (fun x => s.den (γ,x)))
  | _ => True

/-- At a read-only entry all three tags propagate. At any other entry
test only the needed tree laws, on this body and final continuation. -/
def Feedback (s : CTm T Γ ξ l (.lab k)) (t : CTm T Γ ξ (.prod k j) (.lab j))
    (N : LTyR T.parts Γ j) : Prop :=
  ∀ γ e, (N.at γ e).Nonempty → (N.fx e).ro ∨
    (((N.fx e).nb → Iterates T .nb (t.den γ)) ∧
      ((N.fx e).det → Iterates T .det (t.den γ) ∧ Binds T .det (Tree.dagger (t.den γ) e) (s.den γ)))

def LabelSeq (t : CTm T Γ ξ l (.lab k)) (N : LTyR T.parts Γ k) : Prop :=
  match t with
  | .slet s u => ∀ γ e, (N.at γ e).Nonempty → (N.fx e).ro ∨
      ((N.fx e).det → Binds T .det (u.den γ e) (s.den γ))
  | .fix s u => Feedback s u N
  | _ => True

/-- No obligation token is supplied, so a change of lockset is immaterial. -/
def TokenFree (P : CAssn T Γ) : Prop := ∀ γ q, q ∈ P.sat γ → q.2 = Obs.none

/-- A sufficient test on the right of the deterministic choice rule.
It excludes autonomous divergence and joint deadlock beside fitting observers. -/
def OpenTotal (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset A, supp γ ⊆ D → supp q.1 ⊆ D →
    Refinement.NoFault.RunTotal I.Mt T.sem Set.univ (fun _ => ∅) D (r.den γ) q.1

/-- Side conditions on a single application of the published rule.
For a primitive equation use first-segment agreement or a tree law.
An excluded rule has condition False. -/
def Guard (c : SSA.Ref.CRuleD16) (a : CJudg T 𝓔) : Prop :=
  match c with
  | .op | .opFresh | .observe | .sletReg =>
    match a with
    | .reg _ _ r _ ε => RegionSeq r (𝓔.fx ε)
    | _ => True
  | .fix | .fixTotal | .sletLab =>
    match a with
    | .lab _ _ t N => LabelSeq t N
    | _ => True
  | .roInv =>
    match a with
    | .reg μ _ _ P _ => μ = .part ∧ TokenFree P
    | _ => True
  | .det =>
    match a with
    | .eqReg _ _ _ r' P => r'.Local ∨ OpenTotal r' P
    | _ => True
  | .law =>
    match a with
    | .eqReg _ _ r r' P => AgreeAtRuns r r' P ∨ ∀ γ, PoolEqTRuns T (r.den γ) (r'.den γ)
    | _ => True
  | .fixUnif | .congOp | .congOpFresh | .congObserve | .congFork
  | .congJoin | .congDetach | .congNewlock | .congAcquire | .congRelease | .congDestroy => False
  | _ => True

/-- Evidence that one derivation uses only checked instances. This wraps
the original one-step relation. Erasing checks gives the original CDerOn. -/
inductive CheckedOn (Sg : Specs I.toInterpretation) (𝓔 : CEffAlg T) (Ax : CAx T)
    (R : Bool → SSA.Ref.CRuleD16 → Prop) : CJudg T 𝓔 → Prop where
  | node {c a} {X : CJudg T 𝓔 → Prop} : R a.flag c → Guard c a → CStep Sg 𝓔 Ax X c a →
      (∀ j, X j → CheckedOn Sg 𝓔 Ax R j) → CheckedOn Sg 𝓔 Ax R a

/-- For an unannotated rule set, check only steps whose premises are
derivable with that same rule set. -/
def Admissible (Sg : Specs I.toInterpretation) (𝓔 : CEffAlg T) (Ax : CAx T)
    (R : Bool → SSA.Ref.CRuleD16 → Prop) : Prop :=
  ∀ c a, R a.flag c → CStep Sg 𝓔 Ax (CDerOn Sg 𝓔 Ax R) c a → Guard c a

end SSA.RunEffects.Judgment
