module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.EffAlg.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiSharedRuns.Conc.MetaRules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Rules.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref

open _root_.SSA.Specified.Ref (OpSpecs)
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

/-- The forms of judgement.  `μ` is the mode of a typing.  `b` is the flag of an equation: `true`
where the laws of threads and locks may be used. -/
inductive CJudg (T : ThrModel I 𝒩) (𝓔 : CEffAlg T) : Type
  /-- `Γ | k : L ⊢ᵐ r : P ! ε` -/
  | reg (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l)
      (r : CTm T Γ ξ l .reg)
      (P : CAssn T Γ) (ε : 𝓔.E Γ)
  /-- `Γ | k : L ⊢ᵐ t : M` -/
  | lab (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} (L : LTyR T.parts Γ l)
      (t : CTm T Γ ξ l (.lab k))
      (M : LTyR T.parts Γ k)
  /-- `Γ | k : L ⊢ r = r' : P` -/
  | eqReg (b : Bool) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l)
      (r r' : CTm T Γ ξ l .reg)
      (P : CAssn T Γ)
  /-- `Γ | k : L ⊢ t = t' : M` -/
  | eqLab (b : Bool) {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} (L : LTyR T.parts Γ l)
      (t t' : CTm T Γ ξ l (.lab k)) (M : LTyR T.parts Γ k)

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T}

/-! ## The safety clause in a safety relation (notes/concurrent/safety.md 3.1) -/

section SafeIn

variable {𝒪 : OpSpecs T}

/-- The safety clause of a judgement in a moded safety relation: a typing is valid in the relation
of its mode.  For an equation: both sides are valid, in the relation of the partial mode. -/
def CJudg.SafeIn (𝒮 : Specified.Ref.Safety.Moded T 𝒪) : CJudg T 𝓔 → Prop
  | .reg μ L r P _ => (𝒮.rel μ).ValidReg L r P
  | .lab μ L t M => (𝒮.rel μ).ValidLab L t M
  | .eqReg _ L r r' P => (𝒮.rel .part).ValidReg L r P ∧ (𝒮.rel .part).ValidReg L r' P
  | .eqLab _ L t t' M => (𝒮.rel .part).ValidLab L t M ∧ (𝒮.rel .part).ValidLab L t' M

end SafeIn

def CJudg.flag {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
    {W : Type} [NomSepAlg 𝔸 W]
    {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} : CJudg T 𝓔 → Bool
  | .reg _ _ _ _ _ => false
  | .lab _ _ _ _ => false
  | .eqReg b _ _ _ _ => b
  | .eqLab b _ _ _ _ => b

def CJudg.IsTy : CJudg T 𝓔 → Prop
  | .reg _ _ _ _ _ => True
  | .lab _ _ _ _ => True
  | .eqReg _ _ _ _ _ => False
  | .eqLab _ _ _ _ _ => False

/-- An equation with its flag, as a judgement. -/
@[reducible] def CEqJ.judg (b : Bool) : CEqJ T → CJudg T 𝓔
  | .reg L r r' P => .eqReg b L r r' P
  | .lab L t t' M => .eqLab b L t t' M

/-- The judgement with the laws of threads allowed: the flag of an equation is set. -/
def CJudg.thr : CJudg T 𝓔 → CJudg T 𝓔
  | .eqReg _ L r r' P => .eqReg true L r r' P
  | .eqLab _ L t t' M => .eqLab true L t t' M
  | j => j

/-! The declarations in Rules and EqLaw and the two derived families in MetaRules
use exactly the previous constructors. Reindex their public types together.
Their operation-specification parameter is now called `𝒪`. -/

open Lean Meta Elab Command in
run_cmd do
  let families := [``RunOrder.Ref.CLaw, ``RunOrder.Ref.CDer, ``RunOrder.Ref.CDerOn, ``RunOrder.Ref.CStep]
  let roots := [``Designated.Ref.CEffAlg, ``Designated.Ref.CJudg] ++ families
  let rename (n : Name) := Id.run do
    for root in roots do
      if root.isPrefixOf n then
        return n.replacePrefix root (`SSA.Vff77e904.Ref ++ Name.mkSimple root.getString!)
    return n
  let convert (e : Expr) : Expr := Id.run do
    let e := e.replace fun a => match a with
      | .const n us => some (mkConst (rename n) us)
      | _ => none
    return e.replace fun a => match a with
      | .forallE `Sg ty b bi => some (.forallE `𝒪 ty b bi)
      | _ => none
  liftTermElabM do
    let ev ← getConstInfoInduct ``CRuleD16
    for orig in families do
      let iv ← getConstInfoInduct orig
      if orig != ``RunOrder.Ref.CLaw then
        unless iv.ctors.map Name.getString! == ev.ctors.map Name.getString! do
          throwError "Rule order differs from CRuleD16 at {orig}"
      let ctors ← iv.ctors.mapM fun c => do
        let info ← getConstInfoCtor c
        pure ({ name := rename c, type := convert info.type } : Constructor)
      let target := rename orig
      addDecl <| Declaration.inductDecl iv.levelParams iv.numParams
        [{ name := target, type := convert iv.type, ctors }] false
      mkRecOn target
      mkCasesOn target

/-- The equations: the judgements of equality that are derivable.  `b` is `true` where the laws
of threads and locks may be used; `CEq 𝒪 𝓔 Ax false` is "derived without a law of threads"
(decision 23 of notes/lab-assertions-fork.md §9). -/
abbrev CEq (𝒪 : OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (b : Bool) (j : CEqJ T) : Prop :=
  CDer 𝒪 𝓔 Ax (CEqJ.judg b j)

/-- The rules but `eq-effect` and `acquire₁`.  The theorems of the reading before the switch, at an
algebra that gives `⟨acquire₁(v)⟩` the predicate `nb`, are for a set of rules without `acquire₁`
(`CEffAlg.NoAcquire1`); the examples are derived with these rules. -/
def CRule.NoEqEffectA1 (c : CRuleD16) : Prop := c.NoEqEffect ∧ c ≠ .acquire1

instance : DecidablePred CRule.NoEqEffectA1 := fun c =>
  inferInstanceAs (Decidable (c.NoEqEffect ∧ c ≠ .acquire1))

/-- The rules but `eq-effect`, `det`, `fix-unif` and `acquire₁`. -/
def CRule.NoDetA1 (c : CRuleD16) : Prop := CRule.NoEqEffectA1 c ∧ c ≠ .det ∧ c ≠ .fixUnif

instance : DecidablePred CRule.NoDetA1 := fun c =>
  inferInstanceAs (Decidable (CRule.NoEqEffectA1 c ∧ c ≠ .det ∧ c ≠ .fixUnif))

/-- The rules but `eq-effect`, `det`, `fix-unif`, `ro-inv` and `acquire₁`.  The derived rules of
`Generic/Calculus/Conc/AssnLaws.lean` are for a set of rules that has these. -/
def CRule.NoDetRoA1 (c : CRuleD16) : Prop := CRule.NoDetA1 c ∧ c ≠ .roInv

instance : DecidablePred CRule.NoDetRoA1 := fun c =>
  inferInstanceAs (Decidable (CRule.NoDetA1 c ∧ c ≠ .roInv))

variable {𝒪 : OpSpecs T} {Ax : CAx T}

/-- More rules derive more. -/
theorem CDerOn.mono {R R' : Bool → CRuleD16 → Prop} (hR : ∀ b c, R b c → R' b c) {j : CJudg T 𝓔}
    (h : CDerOn 𝒪 𝓔 Ax R j) : CDerOn 𝒪 𝓔 Ax R' j := by
  induction h <;> (rule_by_tag SSA.Vff77e904.Ref.CDerOn <;> first | assumption | exact hR _ _ ‹_›)

/-- A judgement derivable with some of the rules is derivable. -/
theorem CDerOn.toCDer {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) :
    CDer 𝒪 𝓔 Ax j := by
  induction h <;> (rule_by_tag SSA.Vff77e904.Ref.CDer <;> assumption)

/-- A derivable judgement is derivable with every rule. -/
theorem CDer.toOn {j : CJudg T 𝓔} (h : CDer 𝒪 𝓔 Ax j) : CDerOn 𝒪 𝓔 Ax (fun _ _ => True) j := by
  induction h <;> (rule_by_tag SSA.Vff77e904.Ref.CDerOn <;> first | assumption | exact trivial)

end Ref

end SSA.Vff77e904

namespace SSA.Ref.CRuleD16
export _root_.SSA.Vff77e904.Ref.CRule (NoEqEffectA1 NoDetA1 NoDetRoA1)
end SSA.Ref.CRuleD16
