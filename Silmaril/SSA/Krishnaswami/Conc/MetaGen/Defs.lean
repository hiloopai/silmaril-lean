module

public import Silmaril.SSA.Krishnaswami.Conc.MetaFrame.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaThen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaGen.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (S6) Generation (notes/concurrent/theorems.md 6.1, proofs-syntax.md)

A derivation of a typing without `eq-effect` and `ro-inv` can be rearranged so that the rule of the former of its term is
followed by one block of structural rules, in a fixed order.

In Lean an assertion is a set, so "`P` entails a disjunction, under existential quantifiers, of
assertions `Pᵢ`" is said by a tree: `GenReg Sg Ax R X μ L r P ε` is the least relation with

```
rule     a rule c of R that is not structural has the conclusion  Γ | k : L₀ ⊢^μ₀ r : P₀ ! ε₀
         and its premises in X;   μ is below μ₀,  L ≤ L₀,  P ⊢ P₀,  Γ ; P ⊢ ε₀ ≤ ε
∨        P ⊢ P₁ ∨ P₂,  and the relation at P₁ and at P₂
∃        P ⊢ ∃y. P₀,  and the relation at P₀ in Γ, y,  with L, r and ε weakened
⊥        P ⊢ ⊥
```

The leaves are the instances of the rule of the former: at a leaf under `n` nodes `∃` the term is
`r` weakened `n` times, which has the former of `r`.  For a label term, `GenLab Sg Ax R X μ L t M` has
the rule, with `M₀ ≤ M`, and `meet` and `∃`, each followed by `sub`.

* `CRule.isStr`: the structural rules.  `CRule.isGen`: those of the block: the structural rules other
  than `frame`, `then` and `ro-inv`.
* `GenReg`, `GenLab`, `CJudg.Gen`.
* `GenReg.subEffect`, `GenReg.conseq`, `GenReg.narrow`, `GenReg.toMode`, `GenLab.sub`, `GenLab.narrow`,
  `GenLab.toMode`: the block is closed under the structural rules.  For `sub-effect` the inequation
  goes to the leaves: under `∨` at `P ∧ Pᵢ`, by the second half of (F6), and under `∃` by (F1), that
  `≤` is closed under substitution.
* `CDerOn.gen_of_noFrame`: generation, for a set of rules without `frame`, `then` and `ro-inv`.
* `CDerOn.gen`: **(S6)**: for a set of rules that has those of the block and not `ro-inv`, by (S5)
  and (S13).  `CDerOn.gen_reg`, `CDerOn.gen_lab`.  `GenReg.toOn`, `GenLab.toOn`: the converse.
  `cDerOn_iff_gen`.  `CRule.NoRoInv`: all the rules but `ro-inv`, which is such a set.

The inversion lemmas for the formers are in `Conc/MetaInv.lean`.

`eq-effect` and `ro-inv` are excluded as in the notes: `ro-inv` changes the precondition of the rule
before it in a way that is not an instance, and `eq-effect` gives a term the effect of another.
They are structural rules (`CRule.isStr`) that are not in the block.  Without `eq-effect` the
derivation of a typing has no equation (`CDerOn.typing`), so nothing is asked of the laws.  For an
equation, `CJudg.Gen` is its last rule.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

theorem Assn.Entails.refl (P : Assn I Γ) : P.Entails P := fun _ _ h => h

theorem Assn.Entails.trans {P Q R : Assn I Γ} (h : P.Entails Q) (h' : Q.Entails R) : P.Entails R :=
  fun γ _ hw => h' γ (h γ hw)

theorem Assn.Entails.wk {A : S.Ty} {P Q : Assn I Γ} (h : P.Entails Q) :
    (P.wk (A := A)).Entails Q.wk :=
  fun γ _ hw => h γ.1 hw

theorem SubD.trans : {l : S.LTy} → {L M N : LTyR I Γ l} → SubD L M → SubD M N → SubD L N
  | _, _, _, _, .arr h hφ, .arr h' hφ' => .arr (h'.trans h) (hφ.trans hφ')
  | _, _, _, _, .prod h₁ h₂, .prod h₁' h₂' => .prod (h₁.trans h₁') (h₂.trans h₂')
  | _, _, _, _, .top, .top => .top

theorem SubD.wk {A : S.Ty} {l : S.LTy} {L M : LTyR I Γ l} (h : SubD L M) :
    SubD (L.wk (A := A)) M.wk := by
  rw [LTyR.wk_eq_ren, LTyR.wk_eq_ren, ← LTyR.substS_ofRen, ← LTyR.substS_ofRen]
  exact h.substS _

theorem _root_.SSA.Mode.Below.trans {μ μ' μ'' : Mode} (h : Mode.Below μ μ') (h' : Mode.Below μ' μ'') :
    Mode.Below μ μ'' :=
  fun e => h' (h e)

variable {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

/-- (F1): `≤` is kept by weakening. -/
theorem CEffAlg.le_wk {A : S.Ty} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ} (h : 𝓔.le P ε ε') :
    𝓔.le (P.wk (A := A)) (𝓔.wk ε) (𝓔.wk ε') := by
  rw [Assn.wk_eq_ren, ← Assn.substS_ofRen, 𝓔.wk_eq, 𝓔.wk_eq]
  exact 𝓔.le_subst _ h

/-- The structural rules: the rules that are not the rule of a former. -/
def CRule.isStr : CRule → Bool
  | .forgetLab | .subLab | .narrowLab | .meet | .frameLab | .exLab | .conseq | .narrowReg | .or
  | .bot | .frameReg | .exReg | .forgetReg | .subEffectReg | .thenReg | .thenLab | .roInv
  | .eqEffectReg | .eqEffectLab => true
  | _ => false

/-- The structural rules of the block of (S6): all but `frame`, `then` and `ro-inv`. -/
def CRule.isGen : CRule → Bool
  | .forgetLab | .subLab | .narrowLab | .meet | .exLab | .conseq | .narrowReg | .or | .bot | .exReg
  | .forgetReg | .subEffectReg => true
  | _ => false

/-- **Generation, for a region.**  `Γ | k : L ⊢ᵐ r : P ! ε` is the conclusion of the block of
structural rules after instances of the rule of the former of `r`, a rule of `R` with its premises
in `X`. -/
inductive GenReg (Sg : Specs I) (Ax : CAx T) (R : CRule → Prop) (X : CJudg T 𝓔 → Prop) :
    {Γ : Ctx S} → {l : S.LTy} → Mode → LTyR T.parts Γ l → CTm T Γ l .reg → CAssn T Γ → 𝓔.E Γ → Prop
  /-- The rule of the former, then forget-↓, the narrowing of the stoup, `conseq` and
  `sub-effect`. -/
  | rule {Γ : Ctx S} {l : S.LTy} {μ μ₀ : Mode} {L L₀ : LTyR T.parts Γ l} {r : CTm T Γ l .reg}
      {P P₀ : CAssn T Γ} {ε ε₀ : 𝓔.E Γ} (c : CRule) :
      R c → c.isStr = false → CStep Sg 𝓔 Ax X c (.reg μ₀ L₀ r P₀ ε₀) → Mode.Below μ μ₀ → SubD L L₀ →
      P.Entails P₀ → 𝓔.le P ε₀ ε → GenReg Sg Ax R X μ L r P ε
  /-- `∨`, then `conseq`. -/
  | or {Γ : Ctx S} {l : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg}
      {P P₁ P₂ : CAssn T Γ} {ε : 𝓔.E Γ} :
      GenReg Sg Ax R X μ L r P₁ ε → GenReg Sg Ax R X μ L r P₂ ε → P.Entails (P₁.or P₂) →
      GenReg Sg Ax R X μ L r P ε
  /-- `∃`, then `conseq`. -/
  | ex {Γ : Ctx S} {l : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {A : S.Ty}
      {P : CAssn T Γ} {P₀ : CAssn T (A :: Γ)} {ε : 𝓔.E Γ} :
      GenReg Sg Ax R X μ L.wk r.wk P₀ (𝓔.wk ε) → P.Entails P₀.ex → GenReg Sg Ax R X μ L r P ε
  /-- `⊥`, then `sub-effect` and `conseq`. -/
  | bot {Γ : Ctx S} {l : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg}
      {P : CAssn T Γ} {ε : 𝓔.E Γ} : P.Entails .bot → GenReg Sg Ax R X μ L r P ε

/-- **Generation, for a label term.**  `Γ | k : L ⊢ᵐ t : M` is the conclusion of the block of
structural rules after instances of the rule of the former of `t`. -/
inductive GenLab (Sg : Specs I) (Ax : CAx T) (R : CRule → Prop) (X : CJudg T 𝓔 → Prop) :
    {Γ : Ctx S} → {l k : S.LTy} → Mode → LTyR T.parts Γ l → CTm T Γ l (.lab k) → LTyR T.parts Γ k →
    Prop
  /-- The rule of the former, then forget-↓, the narrowing of the stoup and `sub`. -/
  | rule {Γ : Ctx S} {l k : S.LTy} {μ μ₀ : Mode} {L L₀ : LTyR T.parts Γ l}
      {t : CTm T Γ l (.lab k)} {M M₀ : LTyR T.parts Γ k} (c : CRule) :
      R c → c.isStr = false → CStep Sg 𝓔 Ax X c (.lab μ₀ L₀ t M₀) → Mode.Below μ μ₀ → SubD L L₀ →
      SubD M₀ M → GenLab Sg Ax R X μ L t M
  /-- `meet`, then `sub`. -/
  | meet {Γ : Ctx S} {l k : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)}
      {M M₁ M₂ : LTyR T.parts Γ k} :
      GenLab Sg Ax R X μ L t M₁ → GenLab Sg Ax R X μ L t M₂ → SubD (M₁.meet M₂) M → GenLab Sg Ax R X μ L t M
  /-- `∃`, then `sub`. -/
  | ex {Γ : Ctx S} {l k : S.LTy} {μ : Mode} {L : LTyR T.parts Γ l} {t : CTm T Γ l (.lab k)}
      {A : S.Ty} {M : LTyR T.parts Γ k} {M₀ : LTyR T.parts (A :: Γ) k} :
      GenLab Sg Ax R X μ L.wk t.wk M₀ → SubD M₀.ex M → GenLab Sg Ax R X μ L t M

/-- Generation, for a judgement.  An equation is the conclusion of a rule of `R` with its
premises in `X`: the rules of equality are not rearranged. -/
def CJudg.Gen (Sg : Specs I) (Ax : CAx T) (R : CRule → Prop) (X : CJudg T 𝓔 → Prop) :
    CJudg T 𝓔 → Prop
  | .reg μ L r P ε => GenReg Sg Ax R X μ L r P ε
  | .lab μ L t M => GenLab Sg Ax R X μ L t M
  | .eqReg b L r r' P => ∃ c, R c ∧ CStep Sg 𝓔 Ax X c (.eqReg b L r r' P)
  | .eqLab b L t t' M => ∃ c, R c ∧ CStep Sg 𝓔 Ax X c (.eqLab b L t t' M)

variable {R : CRule → Prop}

/-- All the rules but `ro-inv` and `eq-effect`: the largest set of rules that (S6) is about. -/
def CRule.NoRoInv (c : CRule) : Prop := c ≠ .roInv ∧ c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab

end Ref

end SSA
